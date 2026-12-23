import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Charts
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Drawing
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LabelledRegions
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.NoMonogon
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.RegionFaces
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Moves
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.TypeTorsion.Labelled

/-!
# The faces of the graph drawn on a surgery sphere

The graph that a level sphere draws on a surgery sphere has for vertices the meridian discs of the
new torus. The face of a region is the trace over the closed extended sector of the region. Faces
meet only in the level sphere, the corners of a region with connected complement are joined in
its face off it, and so some type is constant on none of these regions.

## Main results

* `Canon.PropertyR.SurgerySphere.exists_type_not_constant_of_drawing`
* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.exists_type_not_constant`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR

/-- Reflections commute with real factors. -/
private theorem mirror_real_mul (σ : Bool) (r : ℝ) (w : ℂ) :
    mirror σ ((r : ℂ) * w) = (r : ℂ) * mirror σ w := by
  rw [← Complex.real_smul, map_smul, Complex.real_smul]

namespace SurgerySphere

variable {K : Knot} (S : SurgerySphere K) {V : Type} [Fintype V] [Nonempty V] {m : ℕ} [NeZero m]
  {Γ : LabelledGraph V m}
  {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereThree}

/-- **A drawing does not represent all types.** Let the vertex discs of a drawing on the reducing
sphere be the meridian discs of radius one half of the new torus, read through the mirror of the
sign, with the darts at the labels, the points of the knot on the level sphere, and let the arcs
lie in the level sphere, whose other points on the surgery sphere form a set closed off the
drawing. If no region has only one corner, some type takes two values at the corners of each of
given regions with connected complements. -/
theorem exists_type_not_constant_of_drawing (hc : IsOpenEmbedding c)
    (G : SphereGraph V (GraphDart V m)) [Fintype (range G.sector)]
    (hrot : ∀ d, Γ.before (G.rotation d) = Γ.after d) (hbase : ∀ d, G.base d = d.1)
    (X : Set (range G.sector)) (hcompl : ∀ x ∈ X, IsPreconnected (x : Set Sphere2)ᶜ)
    (mark : V ≃ S.marks)
    (hsign : ∀ v w, Γ.sign v = Γ.sign w ↔
      S.markSign (mark v : Circle) = S.markSign (mark w : Circle))
    (a b : ZMod m → ℝ) (hab : ∀ i, a i < b i ∧ b i ≤ a i + 2 * π)
    (hnext : ∀ i, Circle.exp (b i) = Circle.exp (a (i + 1)))
    (hdisj : Pairwise fun i k =>
      Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k)))
    (hin : ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ w : ℂ, ‖w‖ < 1 →
      S.tube (Circle.exp s, w) ∉ range fun u => c (u, 0))
    (hlabel : ∀ i, ∀ w : ℂ, ‖w‖ < 1 →
      S.tube (Circle.exp (a i), w) ∈ range fun u => c (u, 0))
    (hgaps : ∀ u, S.tube (u, 0) ∉ range (fun u => c (u, 0)) →
      ∃ i, u ∈ Circle.exp '' Ioo (a i) (b i))
    (hchart : ∀ v, ∀ w ∈ ball (0 : ℂ) 2,
      S.collar (G.chart v w, 0) = S.newTube (mark v, mirror (Γ.sign v) w / 2))
    (hpoint : ∀ v i, G.point (v, i) = mirror (Γ.sign v) (Circle.exp (a i) : ℂ))
    (harc : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ p ∈ S.planar,
      S.map p = S.collar (G.arc d t, 0) → p ∈ range fun u => c (u, 0))
    (hcircles : IsClosed
      ({x | S.collar (x, 0) ∈ S.map '' (S.planar ∩ range fun u => c (u, 0))} \ G.carrier))
    (htwo : ∀ d, ∃ e, e ≠ d ∧ G.sector e = G.sector d) :
    ∃ τ : ZMod m → Bool, ∀ x ∈ X, ∃ d d', G.cornerRegion Γ d = x ∧ G.cornerRegion Γ d' = x ∧
      Γ.value τ d ≠ Γ.value τ d' := by
  classical
  set P : Set SphereThree := range fun u => c (u, 0)
  let J : Sphere2 → S.surgered.carrier := fun x => S.collar (x, 0)
  have hJ : Continuous J := S.collar_isOpenEmbedding.continuous.comp (by fun_prop)
  have hJi : Injective J := fun x y h =>
    congrArg Prod.fst (S.collar_isOpenEmbedding.injective h)
  have hsurj : Surjective G.base := fun v => ⟨(v, 0), hbase _⟩
  have hext : ∀ {d e}, G.sector d = G.sector e → G.extendedSector d = G.extendedSector e :=
    fun h => by simp only [SphereGraph.extendedSector, h]
  let E : range G.sector → Set Sphere2 := fun x => closure (G.extendedSector x.2.choose)
  have hE : ∀ d, E ⟨_, mem_range_self d⟩ = closure (G.extendedSector d) := fun d =>
    congrArg closure (hext (mem_range_self (f := G.sector) d).choose_spec)
  let Face : range G.sector → Set SphereThree := fun x =>
    S.planar ∩ S.map ⁻¹' (J '' E x)
  -- the tube points over the marks, in the charts
  have htube : ∀ v (s r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      S.tube (Circle.exp s, (r : ℂ) * (mark v : Circle)) ∈ S.planar ∧
        S.map (S.tube (Circle.exp s, (r : ℂ) * (mark v : Circle))) =
          J (G.chart v (mirror (Γ.sign v) ((2 * r : ℝ) * (Circle.exp s : ℂ)))) := by
    intro v s r hr
    refine ⟨(S.tube_mem_planar_iff _ _ hr.1).2 (mark v).2, ?_⟩
    have hw : mirror (Γ.sign v) ((2 * r : ℝ) * (Circle.exp s : ℂ)) ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff, norm_mirror, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    show _ = S.collar (_, 0)
    rw [hchart v _ hw, mirror_mirror, S.gluing.gluing () (Circle.exp s) _
      (mul_ne_zero (mod_cast hr.1.ne') (Circle.coe_ne_zero _))]
    refine congrArg S.newTube ?_
    simp [exchangeCircles, Complex.arg_real_mul _ hr.1, Circle.exp_arg, abs_of_pos hr.1,
      Circle.norm_coe, -Circle.coe_exp]
    ring
  -- the dart before a gap and its angle
  have hcorner : ∀ v i, ∃ d : GraphDart V m, d = Γ.after.symm (v, i) ∧
      G.cornerRegion Γ (v, i) = ⟨_, mem_range_self d⟩ ∧
      (∀ s ∈ Ioo (a i) (b i), ∃ φ ∈ Ioo 0 (G.gap d),
        mirror (Γ.sign v) (Circle.exp s : ℂ) = Complex.exp ((φ : ℝ) * Complex.I) * G.point d) ∧
      ∀ φ ∈ Ioo 0 (G.gap d), ∃ s ∈ Ioo (a i) (b i),
        mirror (Γ.sign v) (Circle.exp s : ℂ) =
          Complex.exp ((φ : ℝ) * Complex.I) * G.point d := by
    intro v i
    refine ⟨Γ.after.symm (v, i), rfl, rfl, ?_⟩
    set d := Γ.after.symm (v, i)
    have hrotd : G.rotation d = Γ.before.symm (v, i) := by
      rw [Equiv.eq_symm_apply, hrot, Equiv.apply_symm_apply]
    have hgap := G.gap_mem d
    have hmir : ∀ (σ : Bool) (t : ℝ),
        mirror σ (Circle.exp t : ℂ) = (Circle.exp (if σ then t else -t) : ℂ) := fun σ t => by
      cases σ
      · rw [mirror_false, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]; rfl
      · rfl
    -- the angle of the dart and of the next one
    obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : ℝ, G.point d = (Circle.exp θ : ℂ) ∧
        θ = if Γ.sign v then a i else -a (i + 1) := by
      cases hv : Γ.sign v
      · refine ⟨_, ?_, rfl⟩
        rw [show d = (v, i + 1) by simp [d, LabelledGraph.after, hv], hpoint, hv, hmir]
        simp
      · refine ⟨_, ?_, rfl⟩
        rw [show d = (v, i) by simp [d, LabelledGraph.after, hv], hpoint, hv, hmir]
        simp
    have hexp : Circle.exp (G.gap d) = Circle.exp (b i - a i) ∧ ∀ s,
        mirror (Γ.sign v) (Circle.exp s : ℂ) =
          Complex.exp (((if Γ.sign v then s - a i else b i - s : ℝ) : ℂ) * Complex.I) *
            G.point d := by
      have hp := G.point_rotation d
      rw [hrotd, hθ, ← Circle.coe_exp, ← Circle.coe_mul, ← Circle.exp_add] at hp
      have hcoe : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) * G.point d =
          (Circle.exp (t + θ) : ℂ) := fun t => by
        rw [hθ, ← Circle.coe_exp, ← Circle.coe_mul, ← Circle.exp_add]
      cases hv : Γ.sign v
      · rw [show Γ.before.symm (v, i) = (v, i) by simp [LabelledGraph.before, hv], hpoint, hv,
          hmir, Circle.coe_inj] at hp
        simp only [hv, Bool.false_eq_true, if_false] at hθ' hp ⊢
        have hb : Circle.exp θ = Circle.exp (-b i) := by
          rw [hθ', Circle.exp_neg, Circle.exp_neg, hnext]
        refine ⟨?_, fun s => ?_⟩
        · rw [Circle.exp_add, hb, ← div_eq_iff_eq_mul, ← Circle.exp_sub] at hp
          rw [← hp]
          ring_nf
        · rw [hcoe, hmir, Circle.exp_add, hb, ← Circle.exp_add]
          simp only [Bool.false_eq_true, if_false]
          ring_nf
      · rw [show Γ.before.symm (v, i) = (v, i + 1) by simp [LabelledGraph.before, hv], hpoint, hv,
          hmir, Circle.coe_inj] at hp
        simp only [hv, if_true] at hθ' hp ⊢
        subst hθ'
        refine ⟨?_, fun s => ?_⟩
        · rw [Circle.exp_sub, hnext, hp, Circle.exp_add, mul_div_cancel_right]
        · rw [hcoe, hmir, if_pos rfl, sub_add_cancel]
    have hg : G.gap d = b i - a i := by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp.1
      have := hab i
      have hlt : |(n : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hgap.1, hgap.2, this.1, this.2, Real.pi_pos]
      simpa [Int.abs_lt_one_iff.1 (by exact_mod_cast hlt : |n| < 1)] using hn
    refine ⟨fun s hs => ⟨_, ?_, hexp.2 s⟩,
      fun φ hφ => ⟨if Γ.sign v then a i + φ else b i - φ, ?_, ?_⟩⟩
    · rw [hg]
      split_ifs <;> constructor <;> linarith [hs.1, hs.2]
    · rw [hg] at hφ
      split_ifs <;> constructor <;> linarith [hφ.1, hφ.2]
    · rw [hexp.2]
      congr 4
      split_ifs <;> ring
  -- the point over a strip, in the open sector of the disc at its corner
  have hpoint' : ∀ v (s r : ℝ) (d : GraphDart V m) (φ : ℝ), r ∈ Ioo (0 : ℝ) 1 → d.1 = v →
      mirror (Γ.sign v) (Circle.exp s : ℂ) = Complex.exp ((φ : ℝ) * Complex.I) * G.point d →
      S.map (S.tube (Circle.exp s, (r : ℂ) * (mark v : Circle))) = J (G.chart (G.base d)
        (((2 * r : ℝ) : ℂ) * (Complex.exp ((φ : ℝ) * Complex.I) * G.point d))) := by
    intro v s r d φ hr hdv he
    rw [(htube v s r hr).2, mirror_real_mul, he, hbase, hdv]
  -- a strip is in the face of its corner
  have hstrip : ∀ v i, ∀ s ∈ Ioo (a i) (b i), ∀ r ∈ Ioo (0 : ℝ) 1,
      S.tube (Circle.exp s, (r : ℂ) * (mark v : Circle)) ∈ Face (G.cornerRegion Γ (v, i)) := by
    intro v i s hs r hr
    obtain ⟨d, hde, hd, hang, -⟩ := hcorner v i
    have hdv : d.1 = v := hde ▸ rfl
    obtain ⟨φ, hφ, he⟩ := hang s hs
    refine ⟨(htube v s r hr).1, _, ?_, (hpoint' v s r d φ hr hdv he).symm⟩
    rw [hd, hE]
    exact subset_closure (G.chart_innerWedge_subset_extendedSector rfl (mem_image_of_mem _
      ⟨(2 * r, φ), ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hφ⟩, rfl⟩))
  refine S.exists_type_not_constant hc (G.cornerRegion Γ) X mark hsign a b
    (fun i => (hab i).1) (fun i => (hab i).2)
    hdisj hin hgaps Face (fun x => inter_subset_left) (fun x => ?_) (fun p hp => ?_)
    (fun x y hxy => ?_) hstrip (fun x hx => ?_) fun x _ => ?_
  · -- closed with the core
    have hJF : IsClosed (J '' E x) := (isClosed_closure.isCompact.image hJ).isClosed
    have heq : Face x ∪ coreCircle S.tube =
        ((coreCircle S.tube)ᶜ ∩ S.map ⁻¹' (J '' E x)ᶜ)ᶜ := by
      ext p
      constructor
      · rintro (⟨-, hp⟩ | hp) ⟨h1, h2⟩
        exacts [h2 hp, h1 hp]
      · intro hp
        by_cases h1 : p ∈ coreCircle S.tube
        · exact Or.inr h1
        · have h2 : S.map p ∈ J '' E x := by_contra fun h => hp ⟨h1, h⟩
          obtain ⟨z, -, hz⟩ := id h2
          exact Or.inl ⟨⟨h1, z, hz⟩, h2⟩
    rw [heq, isClosed_compl_iff]
    exact (continuousOn_of_forall_continuousAt fun p hp =>
      (S.isLocalDiffeomorphAt_map hp).contMDiffAt.continuousAt).isOpen_inter_preimage
      S.isOpen_compl_core hJF.isOpen_compl
  · obtain ⟨x, hx⟩ := hp.2
    obtain ⟨d, hd⟩ := G.exists_mem_closure_extendedSector hsurj x
    exact mem_iUnion.2 ⟨⟨_, mem_range_self d⟩, hp, x, (hE d).symm ▸ hd, hx⟩
  · -- faces meet in the level only
    rintro p ⟨⟨hp, z, hz, hzp⟩, -, z', hz', hzp'⟩
    obtain rfl : z = z' := hJi (hzp.trans hzp'.symm)
    obtain ⟨_, d, rfl⟩ := x
    obtain ⟨_, e, rfl⟩ := y
    rw [hE] at hz hz'
    by_contra hP
    have hne : G.sector d ≠ G.sector e := fun h => hxy (Subtype.ext h)
    have hseg : ∀ (k : GraphDart V m) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
        J (G.chart (G.base k) ((r : ℂ) * G.point k)) ≠ S.map p := by
      rintro ⟨v, i⟩ r hr hzp
      rw [hbase, hpoint] at hzp
      rcases hr.1.eq_or_lt with h | hr0
      · rw [← h, Complex.ofReal_zero, zero_mul] at hzp
        have := hchart v 0 (mem_ball_self two_pos)
        rw [map_zero, zero_div] at this
        exact (S.image_map.subset (mem_image_of_mem S.map hp.1))
          ⟨(mark v : Circle), this.symm.trans hzp⟩
      · obtain ⟨-, hmap⟩ := htube v (a i) (r / 2) ⟨by linarith, by linarith [hr.2]⟩
        refine hP ((S.injOn_map hp.1 ?_ ?_) ▸ hlabel i (((r / 2 : ℝ) : ℂ) * (mark v : Circle)) ?_)
        · exact fun hK => ((S.tube_mem_planar_iff _ _ (half_pos hr0)).2 (mark v).2).1 hK
        · rw [hmap, ← hzp, show (2 * (r / 2) : ℝ) = r by ring, mirror_real_mul]
        · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          linarith [hr.2]
    rcases G.closure_extendedSector_inter_subset hsurj hne ⟨hz, hz'⟩ with h | h
    · obtain ⟨k, _, ⟨r, hr, rfl⟩, rfl⟩ := mem_iUnion.1 h
      exact hseg k r hr hzp
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 h
      rcases ht.1.eq_or_lt with rfl | h0
      · exact hseg k 1 ⟨zero_le_one, le_rfl⟩ (by simpa [G.arc_zero] using hzp)
      rcases ht.2.eq_or_lt with rfl | h1
      · exact hseg (G.flip k) 1 ⟨zero_le_one, le_rfl⟩ (by simpa [G.arc_one] using hzp)
      exact hP (harc k t ⟨h0, h1⟩ p hp hzp.symm)
  · -- the corners of a disc region are joined off the level
    obtain ⟨_, d₀, rfl⟩ := x
    -- the open sectors of the discs miss the level
    have hwedge : ∀ e, Disjoint (G.chart (G.base e) '' G.innerWedge e)
        {z | J z ∈ S.map '' (S.planar ∩ P)} := by
      intro e
      rw [disjoint_left]
      rintro _ ⟨_, ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, rfl⟩, rfl⟩ ⟨q, ⟨hq, hqP⟩, hqz⟩
      obtain ⟨d, hde, -, -, hang⟩ := hcorner (Γ.after e).1 (Γ.after e).2
      obtain rfl : d = e := hde.trans (Γ.after.symm_apply_apply e)
      have hdv : d.1 = (Γ.after d).1 := rfl
      obtain ⟨s, hs, he⟩ := hang φ hφ
      have hρ' : ρ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hmap := hpoint' _ s (ρ / 2) d φ hρ' hdv he
      rw [show 2 * (ρ / 2) = ρ by ring] at hmap
      refine hin _ s hs _ ?_ ((S.injOn_map hq.1 (htube _ s _ hρ').1.1
        (hqz.trans hmap.symm)) ▸ hqP)
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ'.1.le]
      exact hρ'.2
    obtain ⟨A₀, hA, hAZ, hAwedge⟩ := G.exists_joining (hcompl _ hx) hcircles hwedge
    have hdom : ∀ z ∈ G.extendedSector d₀, z ∈ S.domain := by
      intro z hz hcore
      obtain ⟨u, hu⟩ := hcore
      have hum : u ∈ S.marks := (S.newTube_mem_iff u 0).1 ⟨z, hu.symm⟩
      obtain ⟨v, hv⟩ := mark.surjective ⟨u, hum⟩
      have hcen : G.chart v 0 = z := hJi (by
        show S.collar (_, 0) = S.collar (z, 0)
        rw [hchart v 0 (mem_ball_self two_pos), map_zero, zero_div, hv, ← hu])
      rcases hz with hz | hz
      · exact connectedComponentIn_subset _ _ hz
          (Or.inl (mem_iUnion.2 ⟨v, 0, mem_closedBall_self zero_le_one, hcen⟩))
      · obtain ⟨e, -, hz⟩ := mem_iUnion₂.1 hz
        exact disjoint_left.1 (G.disjoint_innerWedge_spoked e) hz (Or.inl (mem_iUnion.2
          ⟨(v, 0), 0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, by rw [hbase]; exact hcen⟩))
    let A : Set SphereThree := S.param '' (Subtype.val ⁻¹' A₀)
    refine ⟨A, ?_, ?_, fun v i hi => ?_⟩
    · refine IsPreconnected.image ?_ _ S.contMDiff_param.continuous.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert hA using 1
      exact image_preimage_eq_of_subset fun z hz => ⟨⟨z, hdom z (hAZ hz).1⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hpl : S.param z ∈ S.planar := S.range_param ▸ mem_range_self z
      exact ⟨⟨hpl, z, (hE d₀).symm ▸ subset_closure (hAZ hz).1, (S.map_param z).symm⟩,
        fun hP => (hAZ hz).2 ⟨_, ⟨hpl, hP⟩, S.map_param z⟩⟩
    · obtain ⟨d, hde, hd, hang, -⟩ := hcorner v i
      have hdv : d.1 = v := hde ▸ rfl
      have hs : (a i + b i) / 2 ∈ Ioo (a i) (b i) := by
        constructor <;> linarith [(hab i).1]
      obtain ⟨φ, hφ, he⟩ := hang _ hs
      have hsec : G.sector d = G.sector d₀ := congrArg Subtype.val (hd.symm.trans hi)
      refine ⟨_, hs, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hmap := hpoint' v _ (1 / 2) d φ ⟨by norm_num, by norm_num⟩ hdv he
      have hz : G.chart (G.base d) (((2 * (1 / 2) : ℝ) : ℂ) *
          (Complex.exp ((φ : ℝ) * Complex.I) * G.point d)) ∈ A₀ :=
        hAwedge d hsec (mem_image_of_mem _ ⟨(2 * (1 / 2), φ), ⟨by norm_num, hφ⟩, rfl⟩)
      refine ⟨⟨_, hdom _ (hAZ hz).1⟩, hz, S.injOn_map (S.param_notMem _)
        ((htube v _ _ ⟨by norm_num, by norm_num⟩).1.1) ?_⟩
      rw [S.map_param, hmap]
  · obtain ⟨_, d, rfl⟩ := x
    have key : ∀ e, G.sector e = G.sector d →
        G.cornerRegion Γ (Γ.after e) = ⟨_, mem_range_self d⟩ := fun e he =>
      Subtype.ext ((G.cornerRegion_after e).trans he)
    obtain ⟨e, hne, he⟩ := htwo d
    exact ⟨Γ.after d, Γ.after e, fun h => hne (Γ.after.injective h).symm, key d rfl, key e he⟩

namespace GoodLevel.Drawing

variable {S} {L : S.GoodLevel} (D : L.Drawing)

/-- **The drawing of a good level on the surgery sphere does not represent all types.** As no
region there has only one corner, some type takes two values at the corners of each region with
connected complement. -/
theorem exists_type_not_constant [NeZero S.marks.card] [NeZero L.points.card]
    [Fintype (range D.markDraw.sector)] (X : Set (range D.markDraw.sector))
    (hcompl : ∀ x ∈ X, IsPreconnected (x : Set Sphere2)ᶜ) :
    ∃ τ : ZMod L.points.card → Bool, ∀ x ∈ X, ∃ d d',
      D.markDraw.cornerRegion D.markMap d = x ∧ D.markDraw.cornerRegion D.markMap d' = x ∧
        D.markMap.value τ d ≠ D.markMap.value τ d' := by
  let mark : ZMod S.marks.card ≃ S.marks := Equiv.ofBijective (fun i => ⟨D.mark i, D.mark_mem i⟩)
    ⟨fun i k h => D.marks_gaps.bijOn.injOn (mem_univ i) (mem_univ k) (congrArg Subtype.val h),
      fun u => (D.marks_gaps.bijOn.surjOn u.2).elim fun i hi => ⟨i, Subtype.ext hi.2⟩⟩
  have hmark : ∀ i, (mark i : Circle) = Circle.exp (D.markAngle i) := fun i => rfl
  refine S.exists_type_not_constant_of_drawing L.collar_isOpenEmbedding D.markDraw
    D.before_rotation_markDraw D.base_markDraw X hcompl mark D.markSide_eq_iff D.pointAngle
    D.pointStop D.points_gaps.start_lt D.points_gaps.exp_stop D.points_gaps.disjoint
    (fun i s hs w hw => L.tube_notMem (D.points_gaps.free i s hs) hw.le) (fun i w hw => ?_)
    (fun u hu => D.points_gaps.cover u (L.notMem_points hu)) (fun i w hw => ?_)
    (fun i j => D.point_markDraw (i, j)) (fun d t ht p hp hmap => ?_) ?_
    D.exists_ne_sector_eq_mark
  · exact (L.side_eq_zero_iff _).1 ((L.tube_mem_iff _ w hw.le).2 (D.knotPoint_mem i))
  · rw [hmark, ← D.collar_markDraw i _ (mem_ball_zero_iff.2 (by
      rw [norm_mirror]; exact mem_ball_zero_iff.1 hw)), markMap_sign, mirror_mirror]
  · have ht' := Ioo_subset_Icc_self ht
    rw [S.injOn_map hp.1 (D.arc_mem_planar d.swap t ht').1
      (by rw [hmap, D.map_arc d.swap t ht', Prod.swap_swap])]
    exact mem_range_self _
  · convert D.isClosed_markCircles using 2
    ext x
    constructor
    · rintro ⟨q, ⟨hq, hqP⟩, hqx⟩
      exact ⟨q, hq, (L.side_eq_zero_iff _).2 hqP, hqx⟩
    · rintro ⟨q, hq, hq0, hqx⟩
      exact ⟨q, ⟨hq, (L.side_eq_zero_iff _).1 hq0⟩, hqx⟩

end GoodLevel.Drawing

end SurgerySphere

end Canon.PropertyR
