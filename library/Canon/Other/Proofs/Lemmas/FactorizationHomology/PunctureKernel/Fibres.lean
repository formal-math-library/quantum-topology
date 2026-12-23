import Canon.Other.Proofs.Lemmas.FactorizationHomology.PunctureKernel.Pairs
import Canon.Other.Proofs.Lemmas.Topology.PointedConvex
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic

/-!
# The fibres of the space of pairs

The pairs over one family retract onto the allowed points without centres, an open convex set
without at most one point. So they are path connected, and a functor kills their loops as soon as
it kills, at a constant small factor, small circles round a centre.

## Main results

* `Canon.PunctureKernel.fibresConnected_pairs`: the fibres are path connected.
* `Canon.PunctureKernel.killsFibreLoops_pairs`: the criterion for killing their loops.
-/

open CategoryTheory Set Metric Topology Filter
open scoped unitInterval Real

noncomputable section

namespace Canon

universe v w u

open FibreDescent PointedConvex

namespace FibreDescent

variable {Z : Type*} [TopologicalSpace Z] {C : Type w} [Category.{v} C]
  (G : FundamentalGroupoid Z ⥤ C)

theorem pathImage_eq_id_of_coe {a a' : Z} (l : Path a a) (l' : Path a' a') (h : ∀ t, l' t = l t)
    (hl : pathImage G l = 𝟙 _) : pathImage G l' = 𝟙 _ := by
  rw [pathImage_eq_of_coe G l l' h, hl, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- At the two ends of a homotopy, a loop is killed if it is killed at the other end. -/
theorem pathImage_eq_id_of_homotopy {B : Type*} [TopologicalSpace B] (K : C(I × B, Z)) {b : B}
    (l : Path b b) (h : pathImage G (((Path.refl 1).prod l).map K.continuous) = 𝟙 _) :
    pathImage G (((Path.refl 0).prod l).map K.continuous) = 𝟙 _ := by
  let k : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have e := pathImage_square G K k l
  rw [h, Category.comp_id] at e
  let v := (k.prod (Path.refl b)).map K.continuous
  have hv : pathImage G v ≫ pathImage G v.symm = 𝟙 _ := by
    rw [← pathImage_trans, pathImage_congr G (Path.Homotopic.trans_symm v), pathImage_refl]
  have e' : (pathImage G (((Path.refl 0).prod l).map K.continuous) ≫ pathImage G v) ≫
      pathImage G v.symm = pathImage G v ≫ pathImage G v.symm :=
    congrArg (· ≫ pathImage G v.symm) e.symm |> fun h => by first | exact h | exact h.symm
  rw [Category.assoc, hv, Category.comp_id] at e'
  exact e'

end FibreDescent

namespace PunctureKernel

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1} {r : ℕ}

variable (d) in
/-- The points and factors paired with a family. -/
def fibre (e : DiscEmbeddings o r) : Set (ℂ × ℝ) := {q | (e, q) ∈ pairs d r}

variable (d) in
/-- The fibre in the space of pairs. -/
def fibreIncl (e : DiscEmbeddings o r) : C(fibre d e, pairs d r) :=
  ⟨fun q => ⟨(e, q.1), q.2⟩, by fun_prop⟩

omit [T2Space S] in
theorem convex_factors (e : DiscEmbeddings o r) (y : ℂ) :
    Convex ℝ {ρ : ℝ | (e, (y, ρ)) ∈ pairs d r} :=
  Set.OrdConnected.convex ⟨fun _ ha _ hb _ hc => mem_pairs_of_le hb (ha.2.1.1.trans_le hc.1) hc.2⟩

theorem exists_section (e : DiscEmbeddings o r) :
    ∃ ε : C((allowed d e \ hits d e : Set ℂ), ℝ),
      ∀ y : (allowed d e \ hits d e : Set ℂ), ((y : ℂ), ε y) ∈ fibre d e := by
  refine exists_continuous_forall_mem_convex_of_local_const
    (X := (allowed d e \ hits d e : Set ℂ))
    (t := fun y : (allowed d e \ hits d e : Set ℂ) => {ρ : ℝ | (e, ((y : ℂ), ρ)) ∈ pairs d r})
    (fun y => convex_factors e y) fun y => ?_
  obtain ⟨ε, hε, h⟩ := exists_factor e isCompact_singleton (singleton_subset_iff.2 y.2)
  exact ⟨ε, (show Continuous fun y' : (allowed d e \ hits d e : Set ℂ) =>
      ((e, ((y' : ℂ), ε)) : DiscEmbeddings o r × (ℂ × ℝ))
      by fun_prop).continuousAt.preimage_mem_nhds
    (isOpen_pairs.mem_nhds (h ε ⟨hε, le_rfl⟩ y rfl))⟩

variable (d) in
/-- The homotopy moving the factor linearly to a chosen one. -/
def moveFactor {B : Type*} [TopologicalSpace B] (e : DiscEmbeddings o r) (f g : C(B, fibre d e))
    (h : ∀ b, (f b).1.1 = (g b).1.1) : C(I × B, fibre d e) :=
  ⟨fun p => ⟨((f p.2).1.1, (1 - (p.1 : ℝ)) * (f p.2).1.2 + p.1 * (g p.2).1.2), by
      refine convex_factors e (f p.2).1.1 (f p.2).2 ?_ (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
      show (e, ((f p.2).1.1, (g p.2).1.2)) ∈ pairs d r
      rw [h p.2]
      exact (g p.2).2⟩, by fun_prop⟩

omit [T2Space S] in
theorem moveFactor_zero {B : Type*} [TopologicalSpace B] (e : DiscEmbeddings o r)
    (f g : C(B, fibre d e)) (h : ∀ b, (f b).1.1 = (g b).1.1) (b : B) :
    moveFactor d e f g h (0, b) = f b :=
  Subtype.ext (Prod.ext rfl (by simp [moveFactor]))

omit [T2Space S] in
theorem moveFactor_one {B : Type*} [TopologicalSpace B] (e : DiscEmbeddings o r)
    (f g : C(B, fibre d e)) (h : ∀ b, (f b).1.1 = (g b).1.1) (b : B) :
    moveFactor d e f g h (1, b) = g b :=
  Subtype.ext (Prod.ext (h b) (by simp [moveFactor]))

/-- The fibres of the space of pairs are path connected. -/
theorem fibresConnected_pairs : FibresConnected (pairs d r) := by
  rintro ⟨⟨e, q⟩, ha⟩ ⟨⟨e', q'⟩, hb⟩ (he : e = e')
  subst he
  obtain ⟨ε, hε⟩ := exists_section (d := d) e
  have hA := isPathConnected_diff (convex_allowed (d := d) e) (isOpen_allowed e)
    (subsingleton_hits e) (fun _ h => h.1) (nonempty_allowed_diff e)
  have := isPathConnected_iff_pathConnectedSpace.1 hA
  let sec : C((allowed d e \ hits d e : Set ℂ), fibre d e) :=
    ⟨fun y => ⟨((y : ℂ), ε y), hε y⟩, by fun_prop⟩
  have vert : ∀ p : fibre d e, Joined p (sec ⟨p.1.1, mem_allowed_diff p.2⟩) := fun p =>
    ⟨{ toFun := fun s => moveFactor d e (ContinuousMap.id _)
          ⟨fun p => sec ⟨p.1.1, mem_allowed_diff p.2⟩, by fun_prop⟩ (fun _ => rfl) (s, p)
       continuous_toFun := by fun_prop
       source' := moveFactor_zero e _ _ _ p
       target' := moveFactor_one e _ _ _ p }⟩
  obtain ⟨γ⟩ := (vert ⟨q, ha⟩).trans (((PathConnectedSpace.joined
    (⟨q.1, mem_allowed_diff ha⟩ : (allowed d e \ hits d e : Set ℂ))
    ⟨q'.1, mem_allowed_diff hb⟩).map sec.continuous).trans (vert ⟨q', hb⟩).symm)
  exact ⟨γ.map (fibreIncl d e).continuous, fun _ => rfl⟩

variable {C : Type w} [Category.{v} C]

/-- A functor on pairs kills all loops in fibres if it kills, at constant small factors, small
circles round centres. -/
theorem killsFibreLoops_pairs (G : FundamentalGroupoid (pairs d r) ⥤ C)
    (hcircle : ∀ (e : DiscEmbeddings o r) (i : Fin r) (c : ℂ) (δ ρ : ℝ), 0 < δ → ρ ∈ Ioo 0 1 →
      ‖c‖ + 2 * δ < 1 / 8 →
      (∀ z ∈ closedBall (0 : ℂ) ρ, slot e i z ∈ d.coord.symm '' ball c (δ / 2)) →
      (∀ j ≠ i, ∀ z ∈ closedBall (0 : ℂ) ρ, slot e j z ∉ d.coord.symm '' closedBall c (2 * δ)) →
      ∀ {b : pairs d r} (l : Path b b),
        (∀ t : I, (l t).1 = (e, (c + δ * Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I), ρ))) →
          pathImage G l = 𝟙 _) :
    KillsFibreLoops G := by
  rintro ⟨⟨e, q⟩, hq⟩ L hL
  let Ge : FundamentalGroupoid (fibre d e) ⥤ C :=
    FundamentalGroupoid.map (fibreIncl d e) ⋙ G
  let L' : Path (⟨q, hq⟩ : fibre d e) ⟨q, hq⟩ :=
    { toFun := fun t => ⟨(L t).1.2, by
        have h := (L t).2
        rwa [show (L t).1 = (e, (L t).1.2) from Prod.ext (hL t) rfl] at h⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (congrArg (fun a : pairs d r => a.1.2) L.source)
      target' := Subtype.ext (congrArg (fun a : pairs d r => a.1.2) L.target) }
  suffices pathImage Ge L' = 𝟙 _ from
    pathImage_eq_id_of_coe G (L'.map (fibreIncl d e).continuous) L
      (fun t => Subtype.ext (Prod.ext (hL t) rfl)) this
  obtain ⟨ε, hε⟩ := exists_section (d := d) e
  let sec : C((allowed d e \ hits d e : Set ℂ), fibre d e) :=
    ⟨fun y => ⟨((y : ℂ), ε y), hε y⟩, by fun_prop⟩
  let proj : C(fibre d e, (allowed d e \ hits d e : Set ℂ)) :=
    ⟨fun p => ⟨p.1.1, mem_allowed_diff p.2⟩, by fun_prop⟩
  refine pathImage_eq_id_of_coe Ge
    (((Path.refl 0).prod L').map
      (moveFactor d e (ContinuousMap.id _) (sec.comp proj) fun _ => rfl).continuous) L'
    (fun t => (moveFactor_zero (d := d) e (ContinuousMap.id _) (sec.comp proj) (fun _ => rfl)
      (L' t)).symm) (pathImage_eq_id_of_homotopy Ge _ L' ?_)
  refine pathImage_eq_id_of_coe Ge ((L'.map proj.continuous).map sec.continuous) _
    (fun t => moveFactor_one (d := d) e (ContinuousMap.id _) (sec.comp proj) (fun _ => rfl) (L' t))
    ?_
  refine PointedConvex.pathImage_eq_id (convex_allowed (d := d) e) (isOpen_allowed e)
    (subsingleton_hits e) (fun _ h => h.1) (FundamentalGroupoid.map sec ⋙ Ge) (fun z hz => ?_) _
  obtain ⟨hz', i, hi⟩ := hz
  obtain ⟨δ₀, hδ₀, hsub⟩ := nhds_basis_closedBall.mem_iff.1 ((isOpen_allowed e).mem_nhds hz')
  have h16 : ‖z‖ < 1 / 16 := hz'.1
  set δ := min (δ₀ / 2) (1 / 64)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ δ₀ / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 64 := min_le_right _ _
  have hsub2 : closedBall z (2 * δ) ⊆ allowed d e :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hball : closedBall z (2 * δ) ⊆ ball (0 : ℂ) 1 := fun y hy =>
    mem_ball_zero_iff.2 ((hsub2 hy).1.trans (by norm_num))
  have houtc : ∀ j ≠ i, slot e j 0 ∉ d.coord.symm '' closedBall z (2 * δ) := by
    rintro j hj ⟨y, hy, hy'⟩
    have := subsingleton_hits e (x := y) ⟨hsub2 hy, j, hy'.symm⟩ ⟨hz', i, hi⟩
    exact hj (eq_of_slot_eq e (mem_ball_self one_pos) (mem_ball_self one_pos)
      (hy'.symm.trans ((congrArg d.coord.symm this).trans hi.symm))).1
  have hcont : ∀ j, ContinuousAt (slot e j) 0 := fun j =>
    ((continuousOn_slot (o := o) j).comp_continuous (f := fun w : ball (0 : ℂ) 1 => (e, (w : ℂ)))
      (by fun_prop) fun w => ⟨mem_univ _, w.2⟩) |> fun h =>
      (continuousOn_iff_continuous_domRestrict.2 h).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hin' : ∀ᶠ w in 𝓝 (0 : ℂ), slot e i w ∈ d.coord.symm '' ball z (δ / 2) :=
    (hcont i).preimage_mem_nhds ((d.coord.symm.isOpen_image_of_subset_source isOpen_ball (by
      rw [OpenPartialHomeomorph.symm_source, d.coord_target]
      exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans
        hball)).mem_nhds ⟨z, mem_ball_self (by linarith), hi.symm⟩)
  have hout' : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j ≠ i, slot e j w ∉ d.coord.symm '' closedBall z (2 * δ) :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
      (hcont j).preimage_mem_nhds ((((isCompact_closedBall z (2 * δ)).image_of_continuousOn
        (d.continuousOn_coord_symm.mono hball)).isClosed.isOpen_compl).mem_nhds (houtc j hj))
  obtain ⟨η, hη, hη'⟩ := nhds_basis_closedBall.mem_iff.1 (hin'.and hout')
  have hsphere : sphere z δ ⊆ allowed d e \ hits d e := fun y hy => by
    refine ⟨hsub2 (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hy),
      fun h => ?_⟩
    rw [subsingleton_hits e h ⟨hz', i, hi⟩, mem_sphere, dist_self] at hy
    exact hδ.ne hy
  obtain ⟨ε₀, hε₀, hpairs⟩ := exists_factor e (isCompact_sphere z δ) hsphere
  let ρ := min (min η ε₀) (1 / 2)
  have hρ : 0 < ρ := lt_min (lt_min hη hε₀) (by norm_num)
  have hρη : closedBall (0 : ℂ) ρ ⊆ closedBall 0 η :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨δ, hδ, (closedBall_subset_closedBall (by linarith)).trans hsub2, fun {b} l hl => ?_⟩
  have hlt : ∀ t, (l t : ℂ) ∈ sphere z δ := fun t => by
    rw [hl, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hδ]
  let Sph : Set (allowed d e \ hits d e : Set ℂ) := Subtype.val ⁻¹' sphere z δ
  let low : C(Sph, fibre d e) :=
    ⟨fun y => ⟨((y.1 : ℂ), ρ), hpairs ρ ⟨hρ, (min_le_left _ _).trans (min_le_right _ _)⟩ _ y.2⟩,
      by fun_prop⟩
  let l' : Path (⟨b, l.source ▸ hlt 0⟩ : Sph) ⟨b, l.source ▸ hlt 0⟩ :=
    { toFun := fun t => ⟨l t, hlt t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext l.source
      target' := Subtype.ext l.target }
  show pathImage Ge (l.map sec.continuous) = 𝟙 _
  refine pathImage_eq_id_of_coe Ge
    (((Path.refl 0).prod l').map
      (moveFactor d e (sec.comp ⟨Subtype.val, continuous_subtype_val⟩) low fun _ => rfl).continuous)
    _ (fun t => (moveFactor_zero (d := d) e (sec.comp ⟨Subtype.val, continuous_subtype_val⟩) low
      (fun _ => rfl) (l' t)).symm) (pathImage_eq_id_of_homotopy Ge _ l' ?_)
  refine pathImage_eq_id_of_coe Ge (l'.map low.continuous) _
    (fun t => moveFactor_one (d := d) e (sec.comp ⟨Subtype.val, continuous_subtype_val⟩) low
      (fun _ => rfl) (l' t)) ?_
  refine hcircle e i z δ ρ hδ ⟨hρ, (min_le_right _ _).trans_lt (by norm_num)⟩
    (by linarith) (fun w hw => (hη' (hρη hw)).1) (fun j hj w hw => (hη' (hρη hw)).2 j hj)
    ((l'.map low.continuous).map (fibreIncl d e).continuous) fun t => ?_
  exact Prod.ext rfl (Prod.ext (hl t) rfl)

end PunctureKernel

end Canon

end
