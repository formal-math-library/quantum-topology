import Canon.Other.Proofs.Lemmas.Knot.Tube.BoundarySlopeTransport
import Canon.Other.Proofs.Lemmas.Manifold.DisjointSlope
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition.RegularSide
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ThickDisc
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# Thick meridian discs of a torus side

When the meridian of a bicollared torus in the 3-sphere is null-homotopic in a closed side of it,
that side has a thick disc whose rim is a curve of meridian slope: the loop theorem is applied
with a parallel of the meridian removed from the torus, so the rim misses that parallel.

## Main results

* `Canon.exists_meridian_thickDisc`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

open Smoothing

/-- The parallel `{-1} × S¹` of the meridian has meridian slope. -/
theorem isRepresentedBy_meridian_antipode :
    Slope.meridian.IsRepresentedBy {x : Torus | x.1 = Circle.exp Real.pi} := by
  let ψ : Torus ≃ₜ Torus :=
    (Homeomorph.mulLeft (Circle.exp Real.pi)).prodCongr (Homeomorph.refl Circle)
  have hψ : AreIsotopic (Homeomorph.refl Torus) ψ :=
    ⟨{ toFun := fun q => (q.1, (Circle.exp ((q.1 : ℝ) * Real.pi) * q.2.1, q.2.2))
       invFun := fun q => (q.1, ((Circle.exp ((q.1 : ℝ) * Real.pi))⁻¹ * q.2.1, q.2.2))
       left_inv := fun q => by simp
       right_inv := fun q => by simp
       continuous_toFun := by fun_prop
       continuous_invFun := by fun_prop }, fun _ => rfl, fun x => by simp,
      fun x => by simp [ψ, Prod.map]⟩
  have h : Slope.meridian.IsRepresentedBy SolidTorus.meridian :=
    Slope.ofCoprime_isRepresentedBy isCoprime_one_left meridian_eq_range_torusCurve
  convert Slope.IsRepresentedBy.image h hψ using 1
  ext ⟨u, v⟩
  constructor
  · rintro (rfl : u = _)
    exact ⟨(1, v), rfl, by simp [ψ]⟩
  · rintro ⟨⟨a, b⟩, (rfl : a = 1), h⟩
    exact (congrArg Prod.fst h).symm.trans (mul_one _)

/-- A torus side in the sphere in which the meridian is null-homotopic has, where handles can be
straightened, a thick disc whose rim has meridian slope. -/
theorem exists_meridian_thickDisc (H : ∀ k ≤ 3, HandleStraightens k)
    {e : Torus × ℝ → SphereThree} (he : IsOpenEmbedding e) {V : Set SphereThree}
    (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2) (hfr : frontier V = range fun x => e (x, 0))
    (γ₀ : C(Circle, V)) (hγ₀ : ∀ z, (γ₀ z : SphereThree) = e ((1, z), 0))
    (hnull : γ₀.Nullhomotopic) :
    ∃ d : ℂ × ℝ → SphereThree, IsOpenEmbedding d ∧
      (∀ p, d p ∈ (range fun x => e (x, 0)) ↔ ‖p.1‖ = 1) ∧
      (∀ p, d p ∈ V ↔ ‖p.1‖ ≤ 1) ∧
      ∃ j : Circle × ℝ → Torus, IsOpenEmbedding j ∧
        (∀ (z : Circle) (s : ℝ), e (j (z, s), 0) = d ((z : ℂ), s)) ∧
        Slope.meridian.IsRepresentedBy (range fun z => j (z, 0)) := by
  classical
  obtain ⟨h, f, hf, hfreg, hf0, hfV⟩ := exists_regular_side H he hside hfr
  have hm : IsEmbedding fun x : Torus => e (x, 0) :=
    he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let mid : Torus ≃ₜ range fun x => e (x, 0) := hm.toHomeomorph
  set L : Set Torus := {x | x.1 = Circle.exp Real.pi}
  set K : Set SphereThree := (fun x => e (x, 0)) '' L
  have hK : IsClosed K :=
    ((isClosed_eq continuous_fst continuous_const).isCompact.image hm.continuous).isClosed
  set W : Set SphereThree := h ⁻¹' Kᶜ
  have hW : IsOpen W := hK.isOpen_compl.preimage h.continuous
  have hoff : ∀ x t, t ≠ 0 → e (x, t) ∉ K := fun x t ht ⟨y, _, hy⟩ =>
    ht (congrArg Prod.snd (he.injective hy)).symm
  have hone : ((1 : Circle) = Circle.exp Real.pi) → False := fun h1 => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((Circle.exp_zero).trans h1)
    have h2 : (2 * m + 1 : ℝ) = 0 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have h3 : 2 * m + 1 = 0 := by exact_mod_cast h2
    omega
  have hmer : ∀ z t, e ((1, z), t) ∉ K := fun z t ⟨y, hy, hye⟩ => hone (by
    have h1 : y.1 = 1 := congrArg (fun p : Torus × ℝ => p.1.1) (he.injective hye)
    exact h1.symm.trans hy)
  -- the upper side off the parallel, in the straightened picture
  set X : Set SphereThree := {y | y ∈ W ∧ 0 ≤ f y}
  have hX : ∀ y, y ∉ K → y ∈ V → h.symm y ∈ X := fun y h1 h2 =>
    ⟨by simpa [W] using h1, (hfV _).2 (by simpa using h2)⟩
  -- the push of the side off the torus
  set A : Set SphereThree := e '' (univ ×ˢ Icc 0 2)
  set B : Set SphereThree := V \ e '' (univ ×ˢ Ioo (-2) 2)
  let P : SphereThree → SphereThree := fun y =>
    if hy : y ∈ range e then e (hy.choose.1, max hy.choose.2 1) else y
  have hPe : ∀ p, P (e p) = e (p.1, max p.2 1) := fun p => by
    have hp : ∃ q, e q = e p := ⟨p, rfl⟩
    simp only [P, dif_pos (show e p ∈ range e from hp), he.injective hp.choose_spec]
  have hVcl : IsClosed V := by
    refine isClosed_of_closure_subset fun y hy => ?_
    by_contra hn
    obtain ⟨x, hx⟩ := hfr.subset ⟨hy, fun hi => hn (interior_subset hi)⟩
    exact hn (hx ▸ (hside (x, 0)).2 le_rfl)
  have hPB : EqOn P id B := fun y hy => by
    by_cases hr : y ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      have hp : 2 ≤ p.2 := by
        by_contra hlt
        exact hy.2 ⟨p, ⟨trivial, by linarith [(hside p).1 hy.1], not_le.1 hlt⟩, rfl⟩
      rw [hPe, max_eq_left (by linarith), id]
    · exact dif_neg hr
  have hPc : ContinuousOn P V := by
    have hAc : IsCompact A := (isCompact_univ.prod isCompact_Icc).image he.continuous
    have hA : ContinuousOn P A := by
      have hc : ContinuousOn (fun y => e (((he.toOpenPartialHomeomorph e).symm y).1,
          max ((he.toOpenPartialHomeomorph e).symm y).2 1)) A := by
        have hs : ContinuousOn (he.toOpenPartialHomeomorph e).symm A :=
          (he.toOpenPartialHomeomorph e).continuousOn_symm.mono fun y ⟨p, _, hp⟩ =>
            hp ▸ (he.toOpenPartialHomeomorph e).map_source trivial
        exact he.continuous.comp_continuousOn
          ((continuous_fst.comp_continuousOn hs).prodMk
            ((continuous_snd.max continuous_const).comp_continuousOn hs))
      refine hc.congr fun y hy => ?_
      obtain ⟨p, -, rfl⟩ := hy
      simp only [hPe, he.toOpenPartialHomeomorph_left_inv]
    have hB : ContinuousOn P B := continuousOn_id.congr hPB
    refine (hA.union_of_isClosed hB hAc.isClosed
      (hVcl.sdiff (he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)))).mono fun y hy => ?_
    by_cases hr : y ∈ e '' (univ ×ˢ Ioo (-2) 2)
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hr
      exact Or.inl ⟨p, ⟨trivial, (hside p).1 hy, hp.2.le⟩, rfl⟩
    · exact Or.inr ⟨hy, hr⟩
  have hPV : ∀ y ∈ V, P y ∈ V ∧ P y ∉ K := fun y hy => by
    by_cases hr : y ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      have h1 : (1 : ℝ) ≤ max p.2 1 := le_max_right _ _
      rw [hPe]
      exact ⟨(hside _).2 (by linarith), hoff _ _ (by linarith)⟩
    · simp only [P, dif_neg hr]
      exact ⟨hy, fun ⟨x, _, hx⟩ => hr ⟨_, hx⟩⟩
  -- the meridian bounds a disc there
  let toX : C(V, X) := ⟨fun y => ⟨h.symm (P y), hX _ (hPV y y.2).2 (hPV y y.2).1⟩,
    (h.symm.continuous.comp hPc.domRestrict).subtype_mk _⟩
  let γX : C(Circle, X) := ⟨fun z => ⟨h.symm (e ((1, z), 0)),
    hX _ (hmer z 0) ((hside _).2 le_rfl)⟩, Continuous.subtype_mk (h.symm.continuous.comp
      (he.continuous.comp (by fun_prop))) _⟩
  have hγX : γX.Nullhomotopic := by
    obtain ⟨y, hy⟩ := hnull.comp_right toX
    refine ⟨y, ContinuousMap.Homotopic.trans ⟨?_⟩ hy⟩
    exact
      { toFun := fun q => ⟨h.symm (e ((1, q.2), (q.1 : ℝ))),
          hX _ (hmer q.2 _) ((hside _).2 q.1.2.1)⟩
        continuous_toFun := Continuous.subtype_mk (h.symm.continuous.comp
          (he.continuous.comp (by fun_prop))) _
        map_zero_left := fun z => rfl
        map_one_left := fun z => Subtype.ext (congrArg h.symm (by
          show _ = P (γ₀ z)
          rw [hγ₀, hPe, max_eq_right zero_le_one]
          rfl)) }
  obtain ⟨F₀, hF₀⟩ := exists_disc_extension_of_nullhomotopic hγX
  let F : EuclideanSpace ℝ (Fin 2) → SphereThree := fun p =>
    if hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F₀ ⟨p, hp⟩
    else h.symm (e ((1, 1), 0))
  have hF : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F₀.continuous).congr fun p => ?_
    show (F₀ p : SphereThree) = F p.1
    simp only [F, dif_pos p.2]
  have hFX : MapsTo F (closedBall 0 1) X := fun p hp => by
    simp only [F, dif_pos hp]
    exact (F₀ ⟨p, hp⟩).2
  let R := Complex.orthonormalBasisOneI.repr
  let toC : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun u => ⟨R.symm u, mem_sphere_zero_iff_norm.2 (by
      rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 u.2)⟩, by fun_prop⟩
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // y ∈ W ∧ f y = 0}) :=
    ⟨fun u => ⟨h.symm (e ((1, toC u), 0)), by simpa [W] using hmer (toC u) 0,
      (hf0 _).2 (by simp)⟩, Continuous.subtype_mk (h.symm.continuous.comp
        (he.continuous.comp (by fun_prop))) _⟩
  have hγF : ∀ u, (γ u : SphereThree) = F u := fun u => by
    have hu := sphere_subset_closedBall u.2
    have hr : R (toC u : ℂ) = (u : EuclideanSpace ℝ (Fin 2)) := R.apply_symm_apply _
    have h0 := congrArg Subtype.val (hF₀ (toC u) (hr ▸ hu))
    simp only [F, dif_pos hu]
    refine h0.symm.trans ?_
    exact congrArg (fun p => (F₀ p : SphereThree)) (Subtype.ext hr)
  let ρ : C({y // y ∈ W ∧ f y = 0}, Torus) :=
    ⟨fun y => mid.symm ⟨h y, (hf0 _).1 y.2.2⟩, mid.symm.continuous.comp
      ((h.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hρ : ∀ y, e (ρ y, 0) = h y := fun y => congrArg Subtype.val (mid.apply_symm_apply _)
  have hρn : ¬ (ρ.comp γ).Nullhomotopic := fun hn => by
    let fromC : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun z => ⟨R (z : ℂ), mem_sphere_zero_iff_norm.2
        ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe z))⟩, by fun_prop⟩
    refine one_ne_zero (Circle.eq_zero_of_nullhomotopic_zpow (n := 1) (fun z => ?_)
      ((hn.comp_left fromC).comp_right ContinuousMap.snd))
    have h1 : ρ (γ (fromC z)) = (1, toC (fromC z)) := hm.injective ((hρ _).trans
      (h.apply_symm_apply _))
    show (ρ (γ (fromC z))).2 = _
    rw [h1, zpow_one]
    exact Subtype.ext (R.symm_apply_apply _)
  obtain ⟨d₀, δ, hd₀, hd₀W, hd₀0, hd₀V, hδ, hδn⟩ := exists_thickDisc hW hf.contMDiffOn
    (fun y _ => hfreg y) hF hFX γ hγF ρ hρn
  let d : ℂ × ℝ → SphereThree := h ∘ d₀
  have hd : IsOpenEmbedding d := h.isOpenEmbedding.comp hd₀
  have hd0 : ∀ p, d p ∈ (range fun x => e (x, 0)) ↔ ‖p.1‖ = 1 := fun p =>
    (hf0 _).symm.trans (hd₀0 p)
  have hlev : ∀ q : Circle × ℝ, d₀ ((q.1 : ℂ), q.2) ∈ W ∧ f (d₀ ((q.1 : ℂ), q.2)) = 0 :=
    fun q => ⟨hd₀W (mem_range_self _), (hd₀0 _).2 (Circle.norm_coe q.1)⟩
  let j : Circle × ℝ → Torus := fun q => ρ ⟨_, hlev q⟩
  have hje : ∀ (z : Circle) (s : ℝ), e (j (z, s), 0) = d ((z : ℂ), s) := fun z s => hρ _
  have hjc : Continuous j := ρ.continuous.comp ((hd₀.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)
  have hji : Function.Injective j := fun q q' hq => by
    have h1 := hd.injective ((hje q.1 q.2).symm.trans
      ((congrArg (fun x => e (x, (0 : ℝ))) hq).trans (hje q'.1 q'.2)))
    exact Prod.ext (Subtype.ext (congrArg (fun p : ℂ × ℝ => p.1) h1))
      (congrArg (fun p : ℂ × ℝ => p.2) h1 :)
  have hjo : IsOpenMap j := fun U hU => by
    obtain ⟨U', hU', rfl⟩ := ((IsInducing.subtypeVal.prodMap
      IsInducing.id).isOpen_iff (s := U)).1 hU
    convert (hd.isOpenMap U' hU').preimage hm.continuous using 1
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, (hje q.1 q.2).symm⟩
    · rintro ⟨p, hp, hpx⟩
      have hn : ‖p.1‖ = 1 := (hd0 p).1 ⟨x, hpx.symm⟩
      refine ⟨(⟨p.1, mem_sphere_zero_iff_norm.2 hn⟩, p.2), hp, hm.injective ?_⟩
      exact (hje _ _).trans hpx
  refine ⟨d, hd, hd0, fun p => (hfV _).symm.trans (hd₀V p), j,
    .of_continuous_injective_isOpenMap hjc hji hjo, hje, ?_⟩
  -- the rim misses the parallel
  have hrim : ∀ z, j (z, 0) = ρ (δ z) := fun z => congrArg ρ (Subtype.ext (hδ z).symm)
  have hcurve : IsNontrivialSimpleClosedCurve (range fun z => j (z, 0)) := by
    let c : C(Circle, Torus) := ⟨fun z => j (z, 0), hjc.comp (by fun_prop)⟩
    refine ⟨c, (c.continuous.isClosedEmbedding fun a b hab =>
      congrArg Prod.fst (hji hab)).isEmbedding, rfl, ?_⟩
    rwa [show c = ρ.comp δ from ContinuousMap.ext hrim]
  refine Slope.IsRepresentedBy.of_disjoint (r := OnePoint.infty) isRepresentedBy_meridian_antipode
    hcurve (disjoint_left.2 ?_)
  rintro _ hxL ⟨z, rfl⟩
  exact (hd₀W (mem_range_self ((z : ℂ), (0 : ℝ)))) ⟨j (z, 0), hxL, hje z 0⟩

end Canon

end
