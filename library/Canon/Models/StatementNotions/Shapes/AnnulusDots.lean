/-
Dotted annuli as dotted layers.
-/
import Canon.Models.StatementNotions.DotSlide.Frames
import Canon.Models.StatementNotions.DotSlide.UnknotClasses
import Canon.Models.StatementNotions.Shapes.BareMap
import Canon.Models.StatementNotions.Shapes.Sandwich

/-!
# Dotted annuli

An annulus born along its arc, with the old strands, is the surface of a layer with the map of the
bare annulus.  Every component of it reaches the outer sphere, so every dotted annulus is this
layer dotted, and as the open annulus is connected all of them give one map for each label.  In
`gl₂` homology a label of quantum degree below `1` is a multiple of the value of the disc, which
fills the dot: such a label gives a multiple of the bare map.

## Main results

* `Lasagna.Shape.exists_roundLayer`, `Lasagna.Theory.totalMap_eq_bareMap_of_roundShape`: the
  layer and its map.
* `Lasagna.Diagram.IsDottedAnnulus.isDottedOn`: dotted annuli are dotted on it.
* `Lasagna.Theory.exists_dotMap_eq_smul_totalMap`: labels below a dot fill it.
* `Lasagna.Theory.exists_dotMap_eq_smul_bareMap`: those on an annulus give the bare one.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

namespace Shape

/-- The points of a round annulus with the old strands. -/
theorem carrier_roundShape (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    carrier T (roundShape k i) = strandCylinders T (fun (a : Strand k) _ => a.point) ∪
      {x | ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1,
        x = bornRadius s • (T i (t, bornArc k i s) : E4)} := by
  ext x
  constructor
  · rintro ⟨j, p, v, h | h, t, rfl⟩
    · obtain ⟨a, ρ, hρ, c, -, e⟩ := h
      cases e
      exact Or.inl ⟨a, t, ρ, hρ, rfl⟩
    · obtain ⟨u, hu, c, -, e⟩ := h
      cases e
      exact Or.inr ⟨t, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
  · rintro (⟨a, t, ρ, hρ, rfl⟩ | ⟨t, s, hs, rfl⟩)
    · exact ⟨a.1, (ρ, a.point), _, Or.inl ⟨a, ρ, hρ, 1, one_pos, rfl⟩, t, rfl⟩
    · refine ⟨i, _, _, Or.inr ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, 1, one_pos, rfl⟩,
        t, ?_⟩
      simp only [sub_sub_cancel]
      rfl

/-- The framing of a round annulus with the old strands. -/
theorem normal_roundShape (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    normal T (roundShape k i) = {x | x ∈ strandCylinderField T (fun (a : Strand k) _ => a.point) ∨
      ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1,
        x = radialField (bornRadius s) (T.parallelField (bornArc k i s) Complex.I i t)} := by
  ext x
  constructor
  · rintro ⟨j, p, v, h | h, t, rfl⟩
    · obtain ⟨a, ρ, hρ, c, -, e⟩ := h
      cases e
      exact Or.inl ⟨a, t, ρ, hρ, shellVector_normal _ _ _ _⟩
    · obtain ⟨u, hu, c, -, e⟩ := h
      cases e
      exact Or.inr ⟨t, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, shellVector_normal _ _ _ _⟩
  · rintro (⟨a, t, ρ, hρ, rfl⟩ | ⟨t, s, hs, rfl⟩)
    · exact ⟨a.1, (ρ, a.point), _, Or.inl ⟨a, ρ, hρ, 1, one_pos, rfl⟩, t,
        (shellVector_normal _ _ _ _).symm⟩
    · refine ⟨i, _, _, Or.inr ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, 1, one_pos, rfl⟩,
        t, ?_⟩
      simp only [sub_sub_cancel]
      exact (shellVector_normal _ _ _ _).symm

/-- The open annulus born along the arc. -/
def annulusSheet (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : Set E4 :=
  (fun q : ℝ × ℝ => shellMap T i (bornRadius q.1, q.2, bornArc k i q.1)) '' (Ioo 0 1 ×ˢ univ)

/-- Points of the round annulus have the norm of their radius. -/
theorem norm_bornRadius_smul (i : Fin m) (t s : ℝ) :
    ‖bornRadius s • (T i (t, bornArc k i s) : E4)‖ = bornRadius s := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos]
  rw [bornRadius]
  linarith [Real.sin_le_one (Real.pi * s)]

/-- Inner points of the round annulus are on the open annulus. -/
theorem mem_annulusSheet {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ‖bornRadius s • (T i (t, bornArc k i s) : E4)‖ < 1) :
    bornRadius s • (T i (t, bornArc k i s) : E4) ∈ annulusSheet T k i := by
  rw [norm_bornRadius_smul] at h
  refine ⟨(s, t), ⟨⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩, mem_univ _⟩, rfl⟩
  · rintro rfl
    simp [bornRadius] at h
  · rintro rfl
    simp [bornRadius] at h

/-- The open annulus is preconnected. -/
theorem isPreconnected_annulusSheet : IsPreconnected (annulusSheet T k i) := by
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  refine (contDiff_shellMap T i).continuous.comp ?_
  have h₁ : Continuous bornRadius := by unfold bornRadius; fun_prop
  have h₂ : Continuous (bornArc k i) := (contDiff_bornArc k i).continuous
  fun_prop

variable {D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i))}

/-- The open annulus is an interior part of the layer. -/
theorem annulusSheet_subset
    (hb : ∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : D.surface.HasShape T (roundShape k i)) :
    annulusSheet T k i ⊆ D.surface.carrier \ D.surface.boundary := by
  rintro _ ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
  refine ⟨(hS.carrier_eq.trans (carrier_roundShape T k i)).superset
    (Or.inr ⟨t, s, Ioo_subset_Icc_self hs, rfl⟩), fun h => ?_⟩
  have hn : ‖shellMap T i (bornRadius s, t, bornArc k i s)‖ = bornRadius s :=
    norm_bornRadius_smul i t s
  have hlt : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.1])
      (by nlinarith [Real.pi_pos, hs.2])
  rw [D.boundary_eq'] at h
  rcases h with ⟨p, -, e⟩ | h
  · dsimp only at e
    rw [← e, show ‖Ball.standard.sphereMap p‖ = 1 from norm_eq_of_mem_sphere p, bornRadius] at hn
    linarith
  · obtain ⟨⟨⟩, p, -, e⟩ := mem_iUnion.1 h
    dsimp only at e
    rw [← e, show (D.ball ()).sphereMap p = _ from hb p (sphere_subset_closedBall p.2), norm_smul,
      norm_eq_of_mem_sphere, mul_one, bornRadius] at hn
    norm_num at hn
    linarith [Real.sin_le_one (Real.pi * s)]

/-- Every component of the layer of a round annulus reaches the outer sphere. -/
theorem component_inter_boundary_nonempty
    (hS : D.surface.HasShape T (roundShape k i)) {x : E4} (hx : x ∈ D.surface.carrier) :
    (connectedComponentIn D.surface.carrier x ∩ D.surface.boundary).Nonempty := by
  have hc := hS.carrier_eq.trans (carrier_roundShape T k i)
  obtain ⟨C, hC, hxC, hCS, y, hy, hy1⟩ : ∃ C : Set E4, IsPreconnected C ∧ x ∈ C ∧
      C ⊆ D.surface.carrier ∧ ∃ y ∈ C, ‖y‖ = 1 := by
    rcases hc.subset hx with ⟨a, t, ρ, hρ, rfl⟩ | ⟨t, s, hs, rfl⟩
    · refine ⟨(fun r : ℝ => r • (T a.1 (t, a.point) : E4)) '' Icc ρ 1,
        isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop)),
        mem_image_of_mem _ (left_mem_Icc.2 hρ.2), ?_, _, mem_image_of_mem _ (right_mem_Icc.2 hρ.2),
        by simp [norm_eq_of_mem_sphere]⟩
      rintro _ ⟨r, hr, rfl⟩
      exact hc.superset (Or.inl ⟨a, t, r, ⟨hρ.1.trans hr.1, hr.2⟩, rfl⟩)
    · refine ⟨(fun u : ℝ => bornRadius u • (T i (t, bornArc k i u) : E4)) '' Icc 0 s,
        isPreconnected_Icc.image _ (Continuous.continuousOn ?_),
        mem_image_of_mem _ (right_mem_Icc.2 hs.1), ?_, _, mem_image_of_mem _ (left_mem_Icc.2 hs.1),
        by rw [norm_bornRadius_smul]; simp [bornRadius]⟩
      · have h₁ : Continuous bornRadius := by unfold bornRadius; fun_prop
        have h₂ : Continuous (bornArc k i) := (contDiff_bornArc k i).continuous
        exact h₁.smul (continuous_subtype_val.comp
          ((T.contMDiff i).continuous.comp (continuous_const.prodMk h₂)))
      rintro _ ⟨u, hu, rfl⟩
      exact hc.superset (Or.inr ⟨t, u, ⟨hu.1, hu.2.trans hs.2⟩, rfl⟩)
  refine ⟨y, hC.subset_connectedComponentIn hxC hCS hy, by_contra fun hb => ?_⟩
  have := mem_ball_zero_iff.1 (DotSlide.mem_freeRegion (hCS hy) hb).1
  linarith

omit D in
variable (T k i) in
/-- **The layer of a round annulus.** -/
theorem exists_roundLayer :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)),
      (∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧
      D.surface.HasShape T (roundShape k i) := by
  have hε := half_endWidth_mem T k i
  obtain ⟨f, hfo, hfball, hfsph, hfhalf, hfc, hff, hfn⟩ :=
    (exists_straightening k i T).choose_spec.2.2 _ hε
  obtain ⟨D₀, hb₀, hS₀⟩ :=
    exists_bareLayer T k i hε.1 (hε.2.trans_le (endWidth_spec T k i).2)
  have hd : ∀ g : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, MDifferentiable (𝓡 4) (𝓡 4) g :=
    fun g => g.mdifferentiable (by simp)
  have hinv : ∀ p, f p = p → f.symm p = p := fun p h => by
    conv_lhs => rw [← h]
    exact f.symm_apply_apply p
  have hgball : f.symm '' closedBall 0 1 = closedBall 0 1 := by
    conv_lhs => rw [← hfball]
    rw [image_image]
    simp
  have hgo : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4)
      f.symm := hfo.of_inverse f.apply_symm_apply (hd _) (hd _)
  obtain ⟨D, hDb, hDs⟩ :=
    D₀.exists_carried f.symm hgo hgball fun p hp => hinv p (hfsph p hp)
  have key : ∀ v, tangentMap (𝓡 4) (𝓡 4) f.symm (tangentMap (𝓡 4) (𝓡 4) f v) = v := fun v => by
    rw [← comp_apply (f := tangentMap (𝓡 4) (𝓡 4) f.symm), ← tangentMap_comp (hd _) (hd _),
      show ⇑f.symm ∘ ⇑f = id from funext f.symm_apply_apply, tangentMap_id, id_eq]
  refine ⟨D, fun x hx => ?_, hDs ▸ ⟨?_, ?_, ?_⟩⟩
  · rw [hDb]
    show f.symm ((D₀.ball ()).toFun x) = _
    rw [hb₀]
    refine hinv _ (hfhalf _ ?_)
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  · show f.symm '' D₀.surface.carrier = _
    rw [hS₀.carrier_eq, ← hfc, image_image]
    simp
  · show Prod.map _ _ '' D₀.surface.frames = _
    rw [hS₀.frames_eq, ← hff, image_image]
    exact (image_congr fun v _ => Prod.ext (key v.1) (key v.2)).trans (image_id' _)
  · show tangentMap (𝓡 4) (𝓡 4) f.symm '' D₀.surface.normal = _
    rw [hS₀.normal_eq, ← hfn, image_image]
    exact (image_congr fun v _ => key v).trans (image_id' _)

end Shape

open Shape

/-- **The map of the layer of a round annulus** is that of the bare one. -/
theorem Theory.totalMap_eq_bareMap_of_roundShape.{v, w} {R : Type w} [CommRing R] {N : ℕ}
    (A : Theory.{v} R N) (D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)))
    (hb : ∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : D.surface.HasShape T (roundShape k i)) : A.totalMap D = A.bareMap T k i := by
  have hε := half_endWidth_mem T k i
  obtain ⟨f, hfo, hfball, hfsph, hfhalf, hfc, hff, hfn⟩ :=
    (exists_straightening k i T).choose_spec.2.2 _ hε
  obtain ⟨D₀, hb₀, hS₀⟩ :=
    exists_bareLayer T k i hε.1 (hε.2.trans_le (endWidth_spec T k i).2)
  refine (A.totalMap_eq_of_carried D D₀ f hfo hfball hfsph (fun p hp => ?_) ?_ ?_ ?_).symm.trans
    (A.totalMap_eq_bareMap hε D₀ hb₀ hS₀)
  · rw [hb p hp, hb₀]
    refine hfhalf _ ?_
    rw [mem_closedBall_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  · rw [hS.carrier_eq, hS₀.carrier_eq, hfc]
  · rw [hS.frames_eq, hS₀.frames_eq, hff]
  · rw [hS.normal_eq, hS₀.normal_eq, hfn]

variable {D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i))}
  {E E' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
    (cable T (addPair k i))}

/-- **Dotted annuli are the round layer dotted**, with the centre of the dot on the annulus. -/
theorem Diagram.IsDottedAnnulus.isDottedOn (h : E.IsDottedAnnulus T i)
    (hb : ∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : D.surface.HasShape T (roundShape k i)) :
    D.IsDottedOn E ∧ (E.ball none).toFun 0 ∈ annulusSheet T k i := by
  obtain ⟨hhalf, hinter, hdisc, hcar, hnor⟩ := h
  have hc := hS.carrier_eq.trans (carrier_roundShape T k i)
  refine ⟨Diagram.isDottedOn_of_components (fun _ x hx => (hhalf x hx).trans (hb x hx).symm)
    ?_ ?_ ?_ fun x hx => component_inter_boundary_nonempty hS hx, ?_⟩
  · rw [hc]
    exact hinter
  · rw [hc]
    exact hcar
  · rw [hnor, hS.normal_eq, normal_roundShape]
    ext x
    exact and_comm
  · have h0 : (0 : E4) ∈ flatDisc := ⟨by simp, rfl, rfl⟩
    obtain ⟨t, s, hs, e⟩ := hdisc (mem_image_of_mem _ h0)
    rw [e]
    refine mem_annulusSheet hs ?_
    rw [← e]
    exact mem_ball_zero_iff.1
      (E.image_subset' none (mem_image_of_mem _ (mem_closedBall_self zero_le_one)))

namespace Theory

/-- **A dot labelled by a disc is no dot**: every dotted diagram has then the map of the diagram
below. -/
theorem dotMap_disc_eq_totalMap {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {K K' : SphereLink} {D : Diagram (fun _ : Unit => K) K'}
    {G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'}
    (h : D.IsDottedOn G) {U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hUc : U.surface.carrier = flatDisc) (hUf : U.surface.frames = FlatDisc.discFrames)
    (hUn : U.surface.normal = Set.range FlatDisc.discField) :
    A.dotMap G (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) = A.totalMap D := by
  have hp : (G.ball none).toFun 0 ∈ D.surface.carrier \ D.surface.boundary :=
    DotSlide.centre_mem h
  obtain ⟨G', hG', -, hG'0, hn⟩ := D.exists_isDottedOn hp.1 hp.2 isOpen_univ (mem_univ _)
  rw [A.dotMap_eq_of_slide hG' h (isPreconnected_singleton (x := (G.ball none).toFun 0))
    (singleton_subset_iff.2 hp) hG'0 rfl]
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, dotMap_of, totalMap_of]
  refine Eq.trans (congrArg _ (congrArg _ (funext fun b => ?_)))
    (A.of_evaluate_eq_of_disc hG' hn hUc hUf hUn (fun _ => d) fun _ => v)
  rcases b with _ | ⟨⟩ <;> rfl

variable {F : Type} [Field F] {A : Theory.{0} F 2}

/-- **Labels below a dot fill it**: they give multiples of the map of the diagram below. -/
theorem exists_dotMap_eq_smul_totalMap (hA : A.HasUnlinkValues) {K K' : SphereLink}
    {D : Diagram (fun _ : Unit => K) K'}
    {G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'}
    (h : D.IsDottedOn G) {j : ℤ} (hj : j < 1) (y : A.space roundUnknot (0, j)) :
    ∃ c : F, A.dotMap G y = c • A.totalMap D := by
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  obtain ⟨c, hc⟩ := exists_of_eq_smul_disc hA hUc hUf hUn hj y
  have hfill : ∀ (d : ℤ × ℤ) (v : A.space K d),
      A.dotMap G (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim)
          (DirectSum.of (fun q => A.space K q) d v) =
        A.totalMap D (DirectSum.of (fun q => A.space K q) d v) := fun d v => by
    rw [A.dotMap_disc_eq_totalMap h hUc hUf hUn]
  by_cases hP : (U.surface.degree 2 fun e : Empty => e.elim) = (0, j)
  · revert hfill hc
    generalize A.evaluate U (fun e : Empty => e.elim) (fun e => e.elim) = u
    revert u hP
    generalize (U.surface.degree 2 fun e : Empty => e.elim) = P
    rintro rfl u hc hfill
    obtain rfl : y = c • u := DirectSum.of_injective (β := fun q => A.space roundUnknot q) _ (by
      simpa only [← DirectSum.lof_eq_of F, map_smul] using hc)
    refine ⟨c, DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_⟩
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.smul_apply, ← hfill d v,
      dotMap_of]
    have e := (A.evaluate G fun b : Option Unit => b.elim (0, j) fun _ => d).map_update_smul
      (fun b => match b with
        | none => u
        | some () => v) none c u
    simp only [← DirectSum.lof_eq_of F, ← map_smul]
    refine congrArg _ ((congrArg _ (funext fun b => ?_)).trans (e.trans (congrArg (c • ·)
      (congrArg _ (update_eq_self _ _)))))
    rcases b with _ | ⟨⟩
    · rw [update_self]
      rfl
    · rw [update_of_ne (by simp)]
  · refine ⟨0, ?_⟩
    have h0 := DFunLike.congr_fun hc (0, j)
    rw [DirectSum.of_eq_same, DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hP),
      smul_zero] at h0
    rw [zero_smul]
    refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.zero_apply, dotMap_of]
    rw [MultilinearMap.map_coord_zero (i := none) (h := h0), map_zero]

/-- **An annulus with fewer dots gives a multiple of the bare one.** -/
theorem exists_dotMap_eq_smul_bareMap (hA : A.HasUnlinkValues) (h : E.IsDottedAnnulus T i) {j : ℤ}
    (hj : j < 1) (y : A.space roundUnknot (0, j)) :
    ∃ c : F, A.dotMap E y = c • A.bareMap T k i := by
  obtain ⟨D, hb, hS⟩ := exists_roundLayer T k i
  have hmap := A.totalMap_eq_bareMap_of_roundShape D hb hS
  obtain ⟨c, hc⟩ := exists_dotMap_eq_smul_totalMap hA (h.isDottedOn hb hS).1 hj y
  exact ⟨c, hmap ▸ hc⟩

end Theory

end Lasagna

end
