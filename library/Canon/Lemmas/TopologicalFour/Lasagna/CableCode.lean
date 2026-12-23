import Canon.Knot.DoubleTwist
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TwistTower
import Canon.Lemmas.Diagram.CableCopies
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.LinkPoly.Mutation.ParallelCable
import Canon.Lemmas.TopologicalFour.Lasagna.Arrangement

/-!
# The parallels of a framed knot are presented by one cable code

A knot with a tube whose parallels link it `f` times is given; its parallels through any distinct
points of the disc, run in any directions, are presented by the blackboard cable of any diagram of
writhe `f` of the knot, with as many copies directed along it.  Moving the points in the plane
makes every numbering of the copies possible.  For `f` below the writhe of a given diagram such a
diagram is got by negative curls, and its cable has the homology of the given diagram with cabled
curls in the boxes.

* `TopologicalFour.exists_parallels`: the parallels of a tube.
* `TopologicalFour.exists_reorient_isDiagramOfSphere`: directions of a cable as directions of a
  link.
* `TopologicalFour.isDiagramOfSphere_cable_arrangement`: the cable presents the parallels.
* `TopologicalFour.exists_cable_code`: for the knot `J(2, -3)` framed `-1`.
-/

open scoped Manifold ContDiff
open Metric (sphere)

namespace TopologicalFour

open Diagram Knot

section Motion

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1} {n : ℕ}

/-- The parallels of a tube of a knot through distinct points of the disc form a link. -/
theorem exists_parallels (T : Tube L) {z : Fin n → ℂ} (hz : Function.Injective z) :
    ∃ C : Link (𝓡 3) M n, ∀ j t, C j t = T 0 (t, z j) :=
  ⟨{  isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := fun j t => T 0 (t, z j)
      contMDiff' := fun _ => Tube.contMDiff_comp_curve (T.contMDiff 0) contDiff_id contDiff_const
      periodic' := fun j t => T.periodic 0 t (z j)
      mfderiv_ne_zero' := fun j t => Tube.mfderiv_comp_ne_zero (T.contMDiff 0) (hasDerivAt_id t)
        (hasDerivAt_const t (z j)) (Or.inl one_ne_zero) (T.mfderiv_injective 0 _)
      injective' := fun i j s t h => by
        obtain ⟨-, hw, hk⟩ := T.injective h
        exact ⟨hz hw, hk⟩ }, fun _ _ => rfl⟩

/-- Parallels whose points can be joined by segments without meeting are isotopic. -/
theorem isotopicB_parallels_of_segment (T : Tube L) {z w : Fin n → ℂ}
    (hzw : ∀ u ∈ Set.Icc (0 : ℝ) 1, Function.Injective fun j => (1 - u) • z j + u • w j)
    {C C' : Link (𝓡 3) M n} (hC : ∀ j t, C j t = T 0 (t, z j))
    (hC' : ∀ j t, C' j t = T 0 (t, w j)) : C.IsotopicB C' := by
  set φ := Real.smoothTransition
  have key : ∀ u : ℝ, ∃ F : Link (𝓡 3) M n,
      ∀ j t, F j t = T 0 (t, (1 - φ u) • z j + φ u • w j) := fun u =>
    exists_parallels T (hzw _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩)
  choose F hF using key
  refine ⟨F, fun j => ?_, Link.ext fun j t => ?_, Link.ext fun j t => ?_⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2, (1 - φ p.1) • z j + φ p.1 • w j) :=
      contDiff_snd.prodMk (((contDiff_const.sub
        (Real.smoothTransition.contDiff.comp contDiff_fst)).smul contDiff_const).add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((T.contMDiff_self 0).comp h.contMDiff).congr fun p => hF p.1 j p.2
  · simp [hF, hC, φ]
  · simp [hF, hC', φ]

/-- Parallels through any two tuples of distinct points are isotopic. -/
theorem isotopicB_parallels (T : Tube L) {z w : Fin n → ℂ} (hz : Function.Injective z)
    (hw : Function.Injective w) {C C' : Link (𝓡 3) M n} (hC : ∀ j t, C j t = T 0 (t, z j))
    (hC' : ∀ j t, C' j t = T 0 (t, w j)) : C.IsotopicB C' := by
  -- a direction parallel to none of the differences
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (((Finset.univ : Finset (Fin n × Fin n)).image fun p =>
        (z p.1 - z p.2).im / (z p.1 - z p.2).re) ∪
      ((Finset.univ : Finset (Fin n × Fin n)).image fun p =>
        (w p.1 - w p.2).im / (w p.1 - w p.2).re))
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at ha
  set d : ℂ := ⟨1, a⟩ with hd
  have hd0 : d ≠ 0 := fun h => one_ne_zero (congrArg Complex.re h)
  have hm : Function.Injective fun j : Fin n => ((j : ℕ) : ℝ) • d := fun i j h =>
    Fin.ext (by exact_mod_cast smul_left_injective ℝ hd0 h)
  obtain ⟨C₀, hC₀⟩ := exists_parallels T hm
  have seg : ∀ v : Fin n → ℂ, Function.Injective v →
      (∀ i j, ¬ (v i - v j).im / (v i - v j).re = a) → ∀ u ∈ Set.Icc (0 : ℝ) 1,
        Function.Injective fun j => (1 - u) • v j + u • ((j : ℕ) : ℝ) • d := by
    intro v hv hva u _ i j h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      hd, mul_one] at h1 h2
    by_cases hu : u = 1
    · subst hu
      exact Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ)))
    have hu' : (1 - u) ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
    have h3 : (v i - v j).im = a * (v i - v j).re := mul_left_cancel₀ hu' <| by
      simp only [Complex.sub_re, Complex.sub_im]
      linear_combination h2 - a * h1
    by_cases hre : (v i - v j).re = 0
    · exact hv (sub_eq_zero.1 (Complex.ext hre (by rw [h3, hre, mul_zero]; rfl)))
    · exact absurd (by rw [h3, mul_div_assoc, div_self hre, mul_one]) (hva i j)
  exact (isotopicB_parallels_of_segment T (seg z hz fun i j => ha.1 (i, j)) hC hC₀).trans
    (isotopicB_parallels_of_segment T (seg w hw fun i j => ha.2 (i, j)) hC' hC₀).symm

end Motion

/-- The conjugate of the negatively oriented tube is positive, with the same parallels; so some
tube with the same parallels, up to conjugating their points, preserves orientation. -/
theorem exists_preservesOrientation_conj
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) :
    ∃ (T' : Tube K) (g : ℂ → ℂ), Function.Injective g ∧
      T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ t w, T' 0 (t, g w) = T 0 (t, w)) ∧
      (T'.corePair 0).sphereLinkingNumber 0 1 = (T.corePair 0).sphereLinkingNumber 0 1 := by
  rcases T.preserves_or_preserves_neg 0 (Manifold.sphereOrientation 3)
    Manifold3.stdOrientationRealComplex with h | h
  · refine ⟨T, id, Function.injective_id, fun i => ?_, fun _ _ => rfl, rfl⟩
    rw [Fin.fin_one_eq_zero i]
    exact h
  · refine ⟨T.conj, starRingEnd ℂ, (starRingEnd ℂ).injective, fun i => ?_, fun t w => by simp, ?_⟩
    · rw [Fin.fin_one_eq_zero i]
      exact T.preserves_comp_discConj 0 h
    · congr 1
      refine Link.ext (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
      · rw [Tube.corePair_zero, Tube.corePair_zero]
      · rw [Tube.corePair_one, Tube.corePair_one]
        show T.conj 0 (t, 1) = T 0 (t, 1)
        simp

variable {P : PD} {o : P.Orientation} {k : ℕ}

open Classical in
/-- A direction of the copies in the cable of a knot code is a direction of the components of the
link that it presents, with as many of them reversed. -/
theorem exists_reorient_isDiagramOfSphere
    (e : P.Component ≃ Fin 1) (hP : Nonempty P.Crossing) (hl : P.loops = 0)
    {oE : (P.cable fun _ => k).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2))
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hL : (P.cable fun _ => k).IsDiagramOfSphere oE L) {S : Finset ℕ}
    (hS : ∀ i ∈ S, i < k) (b : Fin k → Bool)
    (hb : (Finset.univ.filter fun j => b j = false).card = S.card) :
    ∃ σ : Equiv.Perm (Fin k),
      (P.cable fun _ => k).IsDiagramOfSphere (arrangement o _ S) ((L.reindex σ).reorient b) := by
  obtain ⟨N, hN, D, ⟨comp, par, hm⟩, hD⟩ := hL
  have : Subsingleton P.Component := e.subsingleton
  obtain ⟨c₀⟩ := hP
  -- the components of the plane diagram follow the numbers of the copies
  have hedge : ∀ x, comp ((P.cable fun _ => k).edge x) = comp x := fun x => by
    rcases hx : oE.out x with _ | _
    · obtain ⟨δ, -, hs, -⟩ := hm.2.2.2.2.2.1 ((P.cable fun _ => k).edge x)
        (by rw [oE.out_edge, hx]; rfl)
      rw [(P.cable fun _ => k).edge_edge] at hs
      exact hs.1.symm
    · obtain ⟨δ, -, hs, -⟩ := hm.2.2.2.2.2.1 x hx
      exact hs.1
  have hcirc : ∀ x y, StateCircles.circleSetoid (P.cable fun _ => k).edge
      (P.cable fun _ => k).opp x y → comp x = comp y := by
    intro x y h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact (hedge u).symm
      · exact (hm.comp_opp u).symm
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  have hmult : ∀ d, P.strandMult (fun _ => k) d = k := fun _ => rfl
  have hex : ∀ i : Fin k, ∃ x : (P.cable fun _ => k).Dart, P.cableIdx _ o x = i := fun i => by
    obtain ⟨x, -, hx, -⟩ := P.exists_cableIdx_eq (fun _ => k) o (c₀, 0) (i := i) (j := i)
      (by rw [hmult]; exact i.2) (by rw [hmult]; exact i.2)
    exact ⟨x, hx⟩
  choose x₀ hx₀ using hex
  have hlt : ∀ x : (P.cable fun _ => k).Dart, P.cableIdx _ o x < k := fun x =>
    (P.cableIdx_lt _ o x).trans_eq (hmult _)
  set g : Fin k → Fin k := fun i => comp (x₀ i) with hg
  have hcomp : ∀ x, comp x = g ⟨_, hlt x⟩ := fun x =>
    hcirc _ _ ((P.circleSetoid_cable_iff (o := o) (j := fun _ => k) x _).2
      ⟨Subsingleton.elim _ _, (hx₀ ⟨_, hlt x⟩).symm⟩)
  have hQl : (P.cable fun _ => k).loops = 0 := by rw [PD.loops_cable_const, hl, mul_zero]
  have hgsurj : Function.Surjective g := by
    intro i
    have hE : IsEmpty {i : Fin k // ∀ t, D i t ∉ D.crossings} := by
      rw [← Fintype.card_eq_zero_iff, ← Nat.card_eq_fintype_card, ← hm.loops_eq, hQl]
    obtain ⟨t, ht⟩ : ∃ t, D i t ∈ D.crossings := by
      by_contra hno
      exact hE.elim ⟨i, fun t ht => hno ⟨t, ht⟩⟩
    obtain ⟨c, -, hc⟩ := hm.bijOn.surjOn ht
    rcases D.no_triple (hm.apply_eq c).symm hc with h | h | h
    · exact absurd ⟨h.1.symm, h.2.imp' Neg.neg fun m hm' => by push_cast; linarith⟩
        (hm.not_sameParam c)
    · exact ⟨_, (hcomp (c, 0)).symm.trans h.1⟩
    · exact ⟨_, (hcomp (c, 1)).symm.trans h.1⟩
  set π : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.surjective_iff_bijective.1 hgsurj)
  -- the relabelling
  set p : Fin k → Prop := fun i => ((π.symm i : Fin k) : ℕ) ∈ S with hp
  have hcard : Fintype.card {j // b j = false} = Fintype.card {i // p i} := by
    rw [Fintype.card_subtype, hb, Fintype.card_subtype]
    refine (Finset.card_bij (fun i _ => ((π.symm i : Fin k) : ℕ)) (fun i hi => ?_)
      (fun i _ j _ h => π.symm.injective (Fin.ext h)) fun m hm' => ?_).symm
    · exact (Finset.mem_filter.1 hi).2
    · exact ⟨π ⟨m, hS m hm'⟩, by simp [hp, hm'], by simp⟩
  set σ : Equiv.Perm (Fin k) := (Fintype.equivOfCardEq hcard).extendSubtype with hσ
  have hbσ : ∀ i, b (σ.symm i) = !decide (p i) := by
    intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [Equiv.symm_apply_apply]
    cases hj : b j
    · have := (Fintype.equivOfCardEq hcard).extendSubtype_mem j hj
      rw [← hσ] at this
      simp [this]
    · have := (Fintype.equivOfCardEq hcard).extendSubtype_not_mem j (by simp [hj])
      rw [← hσ] at this
      simp [this]
  refine ⟨σ, (N.reindex σ).reorient b, (hN.reindex σ).reorient b, (D.reindex σ).reorient b,
    ⟨_, _, (hm.reindex σ).reorient b fun x => ?_⟩, (hD.reindex σ).reorient b⟩
  have hidx : ((π.symm (comp x) : Fin k) : ℕ) = P.cableIdx _ o x := by
    rw [hcomp x, show g ⟨_, hlt x⟩ = π ⟨_, hlt x⟩ from rfl, Equiv.symm_apply_apply]
  rw [hbσ, arrangement_out, hoE]
  simp only [hp, hidx]
  show (o.out ((P.cableTriple (fun _ => k) x.1).1, x.2) == _) = _
  cases o.out ((P.cableTriple (fun _ => k) x.1).1, x.2) <;>
    cases decide (P.cableIdx (fun _ => k) o x ∈ S) <;> rfl

/-- **The cable presents the parallels.**  Let the code `P` be a diagram of the knot `K` whose
writhe is the linking number of `K` with the parallels of a tube `T`.  For every set `S` of copies
and all distinct points `z j`, the cable of `P` with the copies in `S` directed along it is a
diagram of the parallels through `z j`, run backwards where `b j` says, provided that as many
parallels run forwards as `S` has members. -/
theorem isDiagramOfSphere_cable_arrangement
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (e : P.Component ≃ Fin 1)
    (hP : P.IsDiagramOfSphere o K) (hc : Nonempty P.Crossing) (T : Tube K)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = P.writhe o)
    {z : Fin k → ℂ} (hz : Function.Injective z)
    (b : Fin k → Bool) {S : Finset ℕ} (hS : ∀ i ∈ S, i < k)
    (hb : (Finset.univ.filter fun j => b j = false).card = S.card)
    {B : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hB : ∀ j t, B j t = T 0 (Link.flip (b j) t, z j)) :
    (P.cable fun _ => k).IsDiagramOfSphere (arrangement o _ S) B := by
  obtain ⟨T', g, hgi, ho, hTT', hlk⟩ := exists_preservesOrientation_conj T
  rw [← hlk] at hT
  have hpos := (Tube.preservesOrientation_sphere_iff T').1 ho 0 (0, 0)
  have hfr : T'.HasFraming 0 (P.writhe o) :=
    (T'.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0 hpos (T'.parallelLoop 0)
      (T'.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) _).2 hT
  set A := T'.twist fun _ => -P.writhe o with hA
  have hA0 : A.IsZeroFramed := fun i => by
    rw [Subsingleton.elim i 0]
    have h := (T'.hasFraming_twist_iff (fun _ => -P.writhe o) 0 (P.writhe o)).2 hfr
    unfold Tube.HasFraming at h
    rwa [add_neg_cancel, zpow_zero] at h
  have hw : Function.Injective fun j : Fin k => ((j : ℕ) : ℂ) / k := fun i j h => Fin.ext <| by
    have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
    exact_mod_cast (div_left_inj' this).1 h
  obtain ⟨L, hL⟩ := exists_parallels T' hw
  have hpar : IsParallelLink (Manifold.sphereOrientation 3) (P.writhe o) K L := by
    refine isSatelliteLink_knot_iff.2 ⟨fun i => ?_, fun i s => ?_, A, hA0,
      T'.preservesOrientation_twist_sphere ho _, L, fun i s => ?_,
      Link.IsotopicB.refl L⟩
    · refine contDiff_id.prodMk (contDiff_const.mul ?_)
      exact ((Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const))
    · show ‖((i : ℕ) : ℂ) / k * Complex.exp ((P.writhe o : ℂ) * s * Complex.I)‖ < 1
      rw [show (P.writhe o : ℂ) * s * Complex.I = ((P.writhe o * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div,
        Complex.norm_natCast, Complex.norm_natCast,
        div_lt_one (Nat.cast_pos.2 (Fin.pos i))]
      exact_mod_cast i.2
    · rw [hL, hA]
      show _ = T' 0 (Tube.twistMap (-P.writhe o) (parallelPattern k (P.writhe o) i s))
      rw [PD.twistMap_neg_parallelPattern]
  obtain ⟨oE, hoE⟩ := P.exists_orientation_cable (fun _ => k) o
  have : Subsingleton P.Component := e.subsingleton
  have hl : P.loops = 0 := by
    by_contra h
    obtain ⟨c⟩ := hc
    exact Sum.inl_ne_inr (Subsingleton.elim (P.componentOf (c, 0))
      (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩ : P.Component))
  obtain ⟨σ, N, hN, hd⟩ := exists_reorient_isDiagramOfSphere e hc hl hoE
    (hP.cable_of_isParallelLink hoE hpar) hS b hb
  obtain ⟨C, hC⟩ := exists_parallels T' (hgi.comp hz)
  refine ⟨N, ?_, hd⟩
  have e1 : B = C.reorient b := Link.ext fun j t => by
    rw [hB, Link.reorient_apply, hC, Function.comp_apply, hTT']
  rw [e1]
  exact ((isotopicB_parallels T' (hgi.comp hz) (hw.comp σ.injective) hC
    (C' := L.reindex σ) fun j t => hL (σ j) t).reorient b).trans hN

/-- The diagram of `J(2, -3)` has writhe `5`. -/
theorem writhe_doubleTwistDiagram_two_neg_three
    (o : (Knot.doubleTwistDiagram 2 (-3)).Orientation) :
    (Knot.doubleTwistDiagram 2 (-3)).writhe o = 5 := by
  set T := [true, false, false, true, false, true, true, false, true, false, false, true,
    true, false, false, true, true, false, false, true] with hT
  have h : (∀ d : (Knot.doubleTwistDiagram 2 (-3)).Dart,
      T.getD (4 * d.1.val + d.2.val) false =
        !T.getD (4 * ((Knot.doubleTwistDiagram 2 (-3)).edge d).1.val +
          ((Knot.doubleTwistDiagram 2 (-3)).edge d).2.val) false) ∧
      (∀ d : (Knot.doubleTwistDiagram 2 (-3)).Dart,
        T.getD (4 * d.1.val + ((Knot.doubleTwistDiagram 2 (-3)).opp d).2.val) false =
          !T.getD (4 * d.1.val + d.2.val) false) := by
    rw [hT]
    decide +kernel
  let o₀ : (Knot.doubleTwistDiagram 2 (-3)).Orientation :=
    ⟨fun d => T.getD (4 * d.1.val + d.2.val) false,
      fun d => by rw [h.1 d, Bool.not_not], fun d => h.2 d, o.loopDir⟩
  have h5 : (∑ c : (Knot.doubleTwistDiagram 2 (-3)).Crossing,
      if ((T.getD (4 * c.val + 0) false == T.getD (4 * c.val + 1) false) !=
        (Knot.doubleTwistDiagram 2 (-3)).oddOver c) = true then (1 : ℤ) else -1) = 5 := by
    rw [hT]
    decide +kernel
  rw [← h5]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(Knot.doubleTwistDiagram 2 (-3)).sign_eq_of_numComponents_eq_one (by decide +kernel) o o₀ c]
  rfl

/-- **One code for all arrangements of the parallels of `J(2, -3)` framed `-1`.**  Let `D` be its
diagram with five crossings and `k` the number of copies.  There is a code whose cable homology
with empty boxes is that of `D` with six cabled curls in the box, moved by `6 k (k - 1)`, and
whose cable, the copies in `S` directed along it, presents every link of parallels of every tube of
framing `-1`, as many run forwards as `S` has members. -/
theorem exists_cable_code {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {oD : (Knot.doubleTwistDiagram 2 (-3)).Orientation}
    (hD : (Knot.doubleTwistDiagram 2 (-3)).IsDiagramOfSphere oD K)
    (eD : (Knot.doubleTwistDiagram 2 (-3)).Component ≃ Fin 1)
    (cut : (Knot.doubleTwistDiagram 2 (-3)).CutPoints oD) (hk : 0 < k) :
    ∃ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin 1) (cut' : P.CutPoints o),
      P.IsDiagramOfSphere o K ∧ P.writhe o = -1 ∧
      (∀ i q : ℤ, Nonempty
        (PD.boxedHomology e (fun _ => k) (fun _ => hk) cut'
            (fun _ => BarNatan.curlPow ℚ k 0) (fun _ => BarNatan.boundedAbove_curlPow ℚ k 0) i q ≅
          PD.boxedHomology eD (fun _ => k) (fun _ => hk) cut
            (fun _ => BarNatan.curlPow ℚ k 6) (fun _ => BarNatan.boundedAbove_curlPow ℚ k 6) i
            (q + 6 * ((k : ℤ) * ((k : ℤ) - 1))))) ∧
      ∀ (T : Tube K), (T.corePair 0).sphereLinkingNumber 0 1 = -1 →
        ∀ (z : Fin k → ℂ), Function.Injective z → ∀ (b : Fin k → Bool) (S : Finset ℕ),
          (∀ i ∈ S, i < k) → (Finset.univ.filter fun j => b j = false).card = S.card →
          ∀ B : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k,
            (∀ j t, B j t = T 0 (Link.flip (b j) t, z j)) →
            (P.cable fun _ => k).IsDiagramOfSphere (arrangement o _ S) B := by
  obtain ⟨N, hKN, D, ⟨comp, par, hm⟩, M, hNM, hM⟩ := hD
  set F := Diagram.horizontalFramed M hM.deriv_horizontal with hF
  have hhor : ∀ i t, F.framing i t 2 = 0 ∧ inner ℝ (F.framing i t) (deriv (F.toFun i) t) = 0 :=
    fun i t => ⟨by simp [hF], inner_leftNormal_self _⟩
  have hBB : (Knot.doubleTwistDiagram 2 (-3)).IsBlackboardDiagramOf oD F eD :=
    ⟨F, D, comp, par, Knot.FramedLink.IsotopicB.refl F, ⟨hM, hhor⟩, hm,
      fun _ => Subsingleton.elim _ _⟩
  obtain ⟨P, o, e, cut', hP, hhom⟩ :=
    hBB.exists_twist_tower (n := fun _ => k) (hn := fun _ => hk) cut fun _ => 6
  obtain ⟨K', D', comp', par', hK', hD', hm', -⟩ := hP
  have hPK : P.IsDiagramOfSphere o K := by
    refine ⟨N, hKN, D', ⟨comp', par', hm'⟩, K'.toLink, hNM.trans ?_, hD'.1⟩
    exact hK'.toLink
  -- the writhe
  have hw : P.writhe o = -1 := by
    rw [PD.Presents.writhe_eq ⟨comp', par', hm'⟩]
    have hD5 : D.writhe = 5 :=
      (PD.Presents.writhe_eq ⟨comp, par, hm⟩).symm.trans
        (writhe_doubleTwistDiagram_two_neg_three oD)
    obtain ⟨ε₁, hε₁, h1⟩ := F.exists_pos_forall_linkingIntegral_pushoff_twist
      fun _ => -((6 : ℕ) : ℤ)
    obtain ⟨ε₂, hε₂, h2⟩ := hM.exists_pos_linkingIntegral_pushoff (K := F) hhor
    obtain ⟨ε₃, hε₃, h3⟩ := hK'.exists_pos_forall_linkingIntegral_pushoff_eq
    obtain ⟨ε₄, hε₄, h4⟩ := hD'.1.exists_pos_linkingIntegral_pushoff (K := K') hD'.2
    set ε := min (min ε₁ ε₂) (min ε₃ ε₄)
    have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
    have e1 := h1 ε hε ((min_le_left _ _).trans (min_le_left _ _)) 0
    have e2 := h2 ε hε ((min_le_left _ _).trans (min_le_right _ _))
    have e3 := h3 ε hε ((min_le_right _ _).trans (min_le_left _ _)) 0
    have e4 := h4 ε hε ((min_le_right _ _).trans (min_le_right _ _))
    have e5 : Knot.linkingIntegral ((F.twist fun _ => -((6 : ℕ) : ℤ)).toFun 0)
        ((F.twist fun _ => -((6 : ℕ) : ℤ)).pushoff 0 ε) = 4 * Real.pi * ((-1 : ℤ) : ℝ) := by
      refine (show _ = Knot.linkingIntegral (F.toFun 0)
        ((F.twist fun _ => -((6 : ℕ) : ℤ)).pushoff 0 ε) from rfl).trans ?_
      rw [e1, e2, hD5]
      push_cast
      ring
    rw [e5, e4] at e3
    exact_mod_cast (mul_left_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) e3).symm
  have hc : Nonempty P.Crossing := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : P.writhe o = 0 := Fintype.sum_empty _
    omega
  refine ⟨P, o, e, cut', hPK, hw, fun i q => ?_, fun T hT z hz b S hS hb B hB =>
    isDiagramOfSphere_cable_arrangement e hPK hc T (hT.trans hw.symm) hz b hS hb hB⟩
  have := hhom (fun _ => 0) i q
  simpa using this

end TopologicalFour
