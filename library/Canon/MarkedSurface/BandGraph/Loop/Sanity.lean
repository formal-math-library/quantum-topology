/-
Tests of essential loops: the core of an annulus and its crossing sequence, and none in a disc.
-/
import Canon.MarkedSurface.BandGraph.Loop
import Canon.Lemmas.MarkedSurface.BandGraph.ContractibleLoop
import Canon.Lemmas.MarkedSurface.BandGraph.CrossingCount
import Canon.Lemmas.MarkedSurface.BandGraph.PlaneCircles
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.MarkedSurface.BandGraph.Witnesses.AnnulusLoop
import Canon.Lemmas.Brouwer.Sphere
import Canon.Manifold.Models.ClosedBall
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StrictConvexSpace
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopCurve
import Canon.MarkedSurface.BandGraph.Witnesses.CoreTurns

/-!
# Essential loops of the annulus and of the disc

The core circle of the annulus `Circle × [0, 1]` is an essential loop, although it is parallel to
both boundary circles; a parallel circle represents the same loop, and in a triangulation by two
arcs the loop has two crossings. The closed disc without punctures and the plane have no essential
loop, while in the plane with two punctures a circle around both, contractible in the plane, is
essential, and circles around different punctures give different loops. In a compact surface whose
marked points all lie on the boundary, the essential loops are the simple closed curves in the
interior that are not contractible in the surface. The loop twice round the annulus crosses itself
and has four crossings. A loop follows a path in its own direction, not backwards.
-/

noncomputable section

namespace MarkedSurface.LoopTest

open Set Metric Manifold
open scoped Manifold

/-- The annulus. -/
abbrev Annulus : Type := Circle × Icc (0 : ℝ) 1

/-- The model of the annulus. -/
abbrev annulusModel := ((𝓡 1).prod (𝓡∂ 1))

/-- The core circle as a map. -/
def core : C(Circle, Annulus) :=
  ⟨fun z => (z, ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩

/-- The identity of the circle is not nullhomotopic. -/
theorem id_circle_not_nullhomotopic : ¬ (ContinuousMap.id Circle).Nullhomotopic := by
  intro h
  refine Brouwer.not_nullhomotopic_id_sphere (E := ℂ) ?_
  let e : C(sphere (0 : ℂ) 1, Circle) := ⟨fun z => ⟨z.1, z.2⟩, by fun_prop⟩
  let e' : C(Circle, sphere (0 : ℂ) 1) := ⟨fun z => ⟨z.1, z.2⟩, by fun_prop⟩
  exact (h.comp_right e').comp_left e

open Classical in
/-- The core of the annulus is essential, also with a marked point on each boundary circle. -/
theorem core_isEssential :
    IsEssentialLoopCurve annulusModel
      ({((1 : Circle), ⊥), ((1 : Circle), ⊤)} : Finset Annulus) (range core) := by
  refine .of_not_nullhomotopic core (fun a b h => congrArg Prod.fst h) (fun z => ⟨?_, ?_⟩)
    fun h => ?_
  · simp [core, Prod.ext_iff, Subtype.ext_iff]
  · rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    intro h
    have h2 : (core z).2 ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := h.2
    simp [core, Subtype.ext_iff] at h2
  · exact id_circle_not_nullhomotopic (h.comp_right ⟨Prod.fst, continuous_fst⟩)

open Classical in
/-- The loop itself is a representative of its class. -/
theorem core_isRepresentative :
    ∃ ℓ : EssentialLoop annulusModel ({((1 : Circle), ⊥), ((1 : Circle), ⊤)} : Finset Annulus),
      ℓ.IsRepresentative (range core) :=
  ⟨Quot.mk _ ⟨_, core_isEssential⟩, core_isEssential, rfl⟩

/-- A boundary circle of the annulus is no essential loop: loops avoid the boundary. -/
theorem boundary_circle_not_essential :
    ∀ M : Finset Annulus,
      ¬ IsEssentialLoopCurve annulusModel M (range fun z : Circle => ((z, ⊥) : Annulus)) := by
  rintro M ⟨f, -, hf, hint, -⟩
  obtain ⟨z, hz⟩ := (hf.symm ▸ ⟨1, rfl⟩ : ((1 : Circle), (⊥ : Icc (0 : ℝ) 1)) ∈ range f)
  refine (hint z).2 ?_
  rw [hz, ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  exact ⟨mem_univ _, Or.inl rfl⟩

/-- In a compact surface without punctures, all marked points lying on the boundary, the essential
loops are the simple closed curves in the interior that are not contractible in the surface. -/
theorem essential_iff_not_contractible {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S] [T2Space S] {M : Finset S}
    (hM : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (L : Set S) :
    IsEssentialLoopCurve (𝓡∂ 2) M L ↔ ∃ f : C(Circle, S), Function.Injective f ∧ range f = L ∧
      (∀ z, f z ∉ (𝓡∂ 2).boundary S) ∧ ¬ f.Nullhomotopic :=
  isEssentialLoopCurve_iff_of_subset_boundary hM

/-- In the complement of boundary points of the disc every loop is nullhomotopic, so the closed
disc without punctures has no essential loop, whatever is marked on its boundary. -/
theorem disc_no_loop :
    ∀ (M : Finset (ClosedBall 2)), (∀ p ∈ M, p ∈ (𝓡∂ 2).boundary (ClosedBall 2)) →
      ∀ L : Set (ClosedBall 2), ¬ IsEssentialLoopCurve (𝓡∂ 2) M L := by
  rintro M hM L ⟨f, -, -, hoff, hnull⟩
  let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 \ (ClosedBall.val '' ↑M)
  have hbd : ∀ v ∈ ClosedBall.val '' (↑M : Set (ClosedBall 2)), ‖v‖ = 1 := by
    rintro _ ⟨p, hp, rfl⟩
    simpa [ClosedBall.boundary_eq] using hM p hp
  have hK : Convex ℝ K := convex_iff_openSegment_subset.2 fun x hx y hy => by
    rcases eq_or_ne x y with rfl | hne
    · simpa [openSegment_same] using hx
    intro v hv
    have hint := (strictConvex_closedBall ℝ (0 : EuclideanSpace ℝ (Fin 2)) 1).openSegment_subset
      hx.1 hy.1 hne hv
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hint
    exact ⟨mem_closedBall_zero_iff.2 hint.le, fun h => hint.ne (hbd v h)⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K :=
    ⟨by simp, fun h => by simpa using hbd 0 h⟩
  have : ContractibleSpace K := hK.contractibleSpace ⟨0, h0⟩
  let r : C(K, ↥((↑M : Set (ClosedBall 2))ᶜ)) :=
    ⟨fun v => ⟨⟨v.1, v.2.1⟩, fun h => v.2.2 ⟨_, h, rfl⟩⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hin : ∀ z, (f z).val ∈ K := fun z => ⟨(f z).2, fun ⟨p, hp, e⟩ =>
    (hoff z).1 (ClosedBall.ext e ▸ hp)⟩
  let g : C(Circle, K) :=
    ⟨fun z => ⟨(f z).val, hin z⟩, (ClosedBall.continuous_val.comp f.continuous).subtype_mk _⟩
  exact hnull (r.comp g) (fun z => rfl) (((id_nullhomotopic K).comp_left g).comp_right r)

/-- The plane has no essential loop. -/
theorem plane_no_loop : ∀ L : Set ℂ, ¬ IsEssentialLoopCurve 𝓘(ℝ, ℂ) ∅ L := by
  rintro L ⟨f, -, -, -, hnull⟩
  let r : C(ℂ, ↥((↑(∅ : Finset ℂ) : Set ℂ)ᶜ)) :=
    ⟨fun v => ⟨v, by simp⟩, continuous_id.subtype_mk fun v => by simp⟩
  exact hnull (r.comp f) (fun z => rfl) (((id_nullhomotopic ℂ).comp_left f).comp_right r)

/-- The unit circle of the plane as a map. -/
def unitCircle : C(Circle, ℂ) := ⟨fun z => z, continuous_subtype_val⟩

open Classical in
/-- A circle around two punctures of the plane is essential, although it is contractible in the
plane. -/
theorem around_two_punctures_essential :
    IsEssentialLoopCurve 𝓘(ℝ, ℂ) ({0, 1 / 2} : Finset ℂ) (range unitCircle) ∧
      unitCircle.Nullhomotopic := by
  refine ⟨⟨unitCircle, fun a b h => Subtype.ext h, rfl, fun z => ⟨fun h => ?_, ?_⟩,
    fun g hg hn => id_circle_not_nullhomotopic ?_⟩,
    by simpa using (id_nullhomotopic ℂ).comp_left unitCircle⟩
  · have h2 := Circle.norm_coe z
    rcases Finset.mem_insert.1 h with e | e
    · simp [show (z : ℂ) = 0 from e] at h2
    · simp [show (z : ℂ) = 1 / 2 from Finset.mem_singleton.1 e] at h2
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  · have hne : ∀ x : ↥((↑({0, 1 / 2} : Finset ℂ) : Set ℂ)ᶜ), (x : ℂ) ≠ 0 := fun x e =>
      x.2 (by simp [e])
    let r : C(↥((↑({0, 1 / 2} : Finset ℂ) : Set ℂ)ᶜ), Circle) :=
      ⟨fun x => ⟨((‖(x : ℂ)‖⁻¹ : ℝ) : ℂ) * x, mem_sphere_zero_iff_norm.2 (by
          rw [norm_mul, Complex.norm_real, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))])⟩,
        Continuous.subtype_mk ((Complex.continuous_ofReal.comp (continuous_subtype_val.norm.inv₀
          fun x => norm_ne_zero_iff.2 (hne x))).mul continuous_subtype_val) _⟩
    have e : r.comp g = ContinuousMap.id Circle := ContinuousMap.ext fun z => Subtype.ext (by
      show ((‖((g z : ℂ))‖⁻¹ : ℝ) : ℂ) * (g z : ℂ) = (z : ℂ)
      rw [hg z, show unitCircle z = (z : ℂ) from rfl]
      simp [Circle.norm_coe])
    exact e ▸ hn.comp_right r

/-- Either circle of a disjoint union of two circles is a loop, and no class has both as
representatives: isotopies keep a curve in its component. -/
theorem two_circles_distinct :
    (∃ ℓ : EssentialLoop (𝓡 1) (∅ : Finset (Circle ⊕ Circle)),
        ℓ.IsRepresentative (range Sum.inl)) ∧
      ∀ ℓ : EssentialLoop (𝓡 1) (∅ : Finset (Circle ⊕ Circle)),
        ℓ.IsRepresentative (range Sum.inl) → ¬ ℓ.IsRepresentative (range Sum.inr) := by
  have hl : IsEssentialLoopCurve (𝓡 1) (∅ : Finset (Circle ⊕ Circle)) (range Sum.inl) :=
    .of_not_nullhomotopic ⟨Sum.inl, continuous_inl⟩ Sum.inl_injective
      (fun z => ⟨by simp, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]⟩)
      fun hn => id_circle_not_nullhomotopic
        (hn.comp_right (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ :
          C(Circle ⊕ Circle, Circle)))
  refine ⟨⟨Quot.mk _ ⟨_, hl⟩, hl, rfl⟩, ?_⟩
  rintro ℓ ⟨h, rfl⟩ ⟨h', e⟩
  let inLeft : EssentialLoop (𝓡 1) (∅ : Finset (Circle ⊕ Circle)) → Prop :=
    Quot.lift (fun L => ∀ x ∈ L.1, Sum.isLeft x = true) fun L L' hLL => by
      obtain ⟨g, hg, hg0, -, himg⟩ := id hLL
      have key : ∀ x, Sum.isLeft (g 1 x) = Sum.isLeft x := fun x => by
        have hc : Continuous fun t => Sum.isLeft (g t x) :=
          (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
            Continuous (Sum.isLeft : Circle ⊕ Circle → Bool)).comp
            (hg.comp (Continuous.prodMk_left x))
        simpa [hg0] using PreconnectedSpace.constant
          (inferInstance : PreconnectedSpace unitInterval) hc (x := 1) (y := 0)
      apply propext
      rw [← himg, forall_mem_image]
      exact forall₂_congr fun x _ => by rw [key]
  have h0 : inLeft (Quot.mk _ ⟨_, h⟩) := by
    rintro _ ⟨z, rfl⟩
    rfl
  rw [← e] at h0
  simpa using h0 _ ⟨1, rfl⟩

/-- The 2-bracelet of the core: twice round the annulus, with one self-crossing. -/
def bracelet : C(Circle, Annulus) :=
  ⟨fun z => (z ^ 2, projIcc 0 1 zero_le_one (1 / 2 + (z : ℂ).im / 4)), by fun_prop⟩

open Classical in
/-- A bracelet is no essential loop: without its self-crossing it has two components, one above
and one below height one half. -/
theorem bracelet_not_essential :
    ∀ M : Finset Annulus, ¬ IsEssentialLoopCurve annulusModel M (range bracelet) := by
  rintro M ⟨f, hf, hrange, -, -⟩
  have hmid : ∀ z : Circle, ((bracelet z).2 : ℝ) = 1 / 2 + (z : ℂ).im / 4 := fun z => by
    have hz := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
    show (projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  obtain ⟨a, ha⟩ : bracelet 1 ∈ range f := hrange ▸ mem_range_self 1
  let height : Circle → ℝ := fun x => ((f x).2 : ℝ)
  have hne : ∀ x ∈ ({a}ᶜ : Set Circle), height x ≠ 1 / 2 := by
    intro x hx hhalf
    obtain ⟨z, hz⟩ : f x ∈ range bracelet := hrange ▸ mem_range_self _
    simp only [height, ← hz, hmid] at hhalf
    have him : (z : ℂ).im = 0 := by linarith
    have hsq : z ^ 2 = 1 := Circle.ext (by
      have h1 := Circle.normSq_coe z
      rw [Complex.normSq_apply, him] at h1
      simp [Complex.ext_iff, sq, him]
      linarith)
    refine hx (hf (hz.symm.trans ((?_ : bracelet z = bracelet 1).trans ha.symm)))
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show z ^ 2 = (1 : Circle) ^ 2
      rw [hsq, one_pow]
    · rw [hmid, hmid, him]
      simp
  have hmem : ∀ z : Circle, (z : ℂ).im ≠ 0 → 1 / 2 + (z : ℂ).im / 4 ∈ height '' {a}ᶜ := by
    intro z hz
    obtain ⟨x, hx⟩ : bracelet z ∈ range f := hrange ▸ mem_range_self z
    have hval : height x = 1 / 2 + (z : ℂ).im / 4 := by simp only [height, hx, hmid]
    refine ⟨x, fun hxa => ?_, hval⟩
    rw [show x = a from hxa] at hval
    simp only [height, ha, hmid] at hval
    simp at hval
    exact hz (by linarith)
  have hI : IsPreconnected (height '' {a}ᶜ) :=
    (Circle.isPathConnected_compl_singleton a).isConnected.isPreconnected.image _
      (by fun_prop : Continuous height).continuousOn
  obtain ⟨x, hx, h⟩ := hI.Icc_subset
    (hmem (Circle.exp (-(Real.pi / 2))) (by simp [Circle.coe_exp]))
    (hmem (Circle.exp (Real.pi / 2)) (by simp [Circle.coe_exp]))
    (show (1 / 2 : ℝ) ∈ Icc _ _ by constructor <;> norm_num [Circle.coe_exp])
  exact hne x hx h

open Classical in
/-- A loop does not run through a marked point. -/
theorem marked_not_essential :
    ¬ IsEssentialLoopCurve annulusModel ({core 1} : Finset Annulus) (range core) := by
  rintro ⟨f, -, hf, hint, -⟩
  obtain ⟨z, hz⟩ : core 1 ∈ range f := hf ▸ mem_range_self 1
  exact (hint z).1 (by simp [hz])

/-- The circle at height one third. -/
def coreThird : C(Circle, Annulus) :=
  ⟨fun z => (z, ⟨1 / 3, by norm_num, by norm_num⟩), by fun_prop⟩

/-- The parabola that moves one half down to one third at time one. -/
def lower (t : unitInterval) (y : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨y - 2 / 3 * t * y * (1 - y), by
    constructor <;> nlinarith [t.2.1, t.2.2, y.2.1, y.2.2, mul_nonneg y.2.1 (sub_nonneg.2 y.2.2),
      mul_nonneg (sub_nonneg.2 t.2.2) (mul_nonneg y.2.1 (sub_nonneg.2 y.2.2))]⟩

open Classical in
/-- The circle at height one third is essential too, and it represents the loop of the core, both
boundary circles being marked: the isotopy between them keeps the marks where they are. -/
theorem core_parallel :
    ∀ ℓ : EssentialLoop annulusModel ({((1 : Circle), ⊥), ((1 : Circle), ⊤)} : Finset Annulus),
      ℓ.IsRepresentative (range core) → ℓ.IsRepresentative (range coreThird) := by
  rintro ℓ ⟨h, rfl⟩
  have h' : IsEssentialLoopCurve annulusModel
      ({((1 : Circle), ⊥), ((1 : Circle), ⊤)} : Finset Annulus) (range coreThird) := by
    refine .of_not_nullhomotopic coreThird (fun a b h => congrArg Prod.fst h) (fun z => ⟨?_, ?_⟩)
      fun h => ?_
    · simp [coreThird, Prod.ext_iff, Subtype.ext_iff]
    · rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
      intro h
      have h2 : (coreThird z).2 ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := h.2
      simp [coreThird, Subtype.ext_iff] at h2
    · exact id_circle_not_nullhomotopic (h.comp_right ⟨Prod.fst, continuous_fst⟩)
  refine ⟨h', Eq.symm ?_⟩
  have hcont : Continuous fun p : unitInterval × Icc (0 : ℝ) 1 => lower p.1 p.2 :=
    Continuous.subtype_mk (by fun_prop) _
  have hmono : ∀ t, StrictMono (lower t) := fun t a b hab => by
    have hab' : (a : ℝ) < b := hab
    show (a : ℝ) - 2 / 3 * t * a * (1 - a) < b - 2 / 3 * t * b * (1 - b)
    nlinarith [t.2.1, t.2.2, a.2.1, b.2.1, a.2.2, b.2.2,
      mul_nonneg t.2.1 (sub_pos.2 hab').le, mul_le_mul_of_nonneg_right t.2.2 (sub_pos.2 hab').le,
      mul_nonneg (mul_nonneg t.2.1 (sub_pos.2 hab').le) (add_nonneg a.2.1 b.2.1)]
  have hsurj : ∀ t, Function.Surjective (lower t) := fun t y => by
    have hc : Continuous (lower t) := hcont.comp (Continuous.prodMk_right t)
    have h0 : lower t ⊥ = ⊥ := Subtype.ext (by simp [lower])
    have h1 : lower t ⊤ = ⊤ := Subtype.ext (by simp [lower])
    exact intermediate_value_univ (⊥ : Icc (0 : ℝ) 1) ⊤ hc ⟨by rw [h0]; exact bot_le,
      by rw [h1]; exact le_top⟩
  let g : unitInterval → Annulus ≃ₜ Annulus := fun t =>
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun p : Annulus => ((p.1, lower t p.2) : Annulus))
        ⟨fun a b e => Prod.ext (congrArg Prod.fst e :)
          ((hmono t).injective (congrArg Prod.snd e :)),
         fun p => ⟨(p.1, (hsurj t p.2).choose), Prod.ext rfl (hsurj t p.2).choose_spec⟩⟩)
      (continuous_fst.prodMk (hcont.comp (continuous_const.prodMk continuous_snd)))
  refine Quot.sound ⟨g, ?_, ?_, fun t x hx => ?_, ?_⟩
  · exact (continuous_fst.comp continuous_snd).prodMk
      (hcont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  · refine Homeomorph.ext fun p => Prod.ext rfl (Subtype.ext ?_)
    show (p.2 : ℝ) - 2 / 3 * ((0 : unitInterval) : ℝ) * p.2 * (1 - p.2) = p.2
    simp
  · show ((x.1, lower t x.2) : Annulus) = x
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact Prod.ext rfl (Subtype.ext (by simp [lower]))
  · show g 1 '' range core = range coreThird
    rw [← range_comp]
    refine congrArg range (funext fun z => Prod.ext rfl (Subtype.ext ?_))
    show ((1 : ℝ) / 2) - 2 / 3 * ((1 : unitInterval) : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 / 3
    norm_num

open Classical in
/-- In the plane with punctures at `0` and `3` the unit circle around either is essential, and
they are different loops, although a translation of the plane carries one onto the other. -/
theorem two_punctures_distinct :
    (∃ ℓ : EssentialLoop 𝓘(ℝ, ℂ) ({0, 3} : Finset ℂ), ℓ.IsRepresentative (sphere 0 1)) ∧
    (∃ ℓ : EssentialLoop 𝓘(ℝ, ℂ) ({0, 3} : Finset ℂ), ℓ.IsRepresentative (sphere 3 1)) ∧
      ∀ ℓ : EssentialLoop 𝓘(ℝ, ℂ) ({0, 3} : Finset ℂ),
        ℓ.IsRepresentative (sphere 0 1) → ¬ ℓ.IsRepresentative (sphere 3 1) := by
  have hess : ∀ c : ℂ, c = 0 ∨ c = 3 →
      IsEssentialLoopCurve 𝓘(ℝ, ℂ) ({0, 3} : Finset ℂ) (sphere c 1) := fun c hc => by
    refine ⟨PlaneCircles.around c, PlaneCircles.around_injective c, PlaneCircles.range_around c,
      fun z => ⟨fun h => ?_, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]⟩,
      fun g hg => PlaneCircles.not_nullhomotopic_around
        (by rcases hc with rfl | rfl <;> simp) g hg⟩
    have h1 := mem_sphere.1 (PlaneCircles.mem_sphere_around c z)
    rcases hc with rfl | rfl <;> rcases Finset.mem_insert.1 h with e | e <;>
      (try rw [Finset.mem_singleton] at e) <;> rw [e] at h1 <;> norm_num at h1
  refine ⟨⟨_, hess 0 (Or.inl rfl), rfl⟩, ⟨_, hess 3 (Or.inr rfl), rfl⟩, ?_⟩
  rintro ℓ ⟨h, rfl⟩ ⟨h', e⟩
  let Moved : Set ℂ → Prop := fun L => AmbientIsotopic (↑({0, 3} : Finset ℂ)) (sphere 0 1) L
  let reach : EssentialLoop 𝓘(ℝ, ℂ) ({0, 3} : Finset ℂ) → Prop :=
    Quot.lift (fun L => Moved L.1) fun L L' hLL => propext
      ⟨fun hL => exists_isotopy_trans hL hLL,
        fun hL => exists_isotopy_trans hL (exists_isotopy_symm hLL)⟩
  have h0 : reach (Quot.mk _ ⟨_, h⟩) := exists_isotopy_refl _ _
  rw [← e] at h0
  exact PlaneCircles.not_isotopic_around (by simp) h0

/-- A map of the circle parametrises at most one essential loop. -/
theorem isParametrisation_unique {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {M : Finset S} {ℓ ℓ' : EssentialLoop I M}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (h : ℓ.IsParametrisation ζ)
    (h' : ℓ'.IsParametrisation ζ) : ℓ = ℓ' :=
  h.2.2.symm.trans h'.2.2

/-- In a triangulation of a surface by two arcs some essential loop has a crossing sequence with
two crossings: the core of the annulus. -/
theorem exists_crossingSequence : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ℓ : EssentialLoop (𝓡∂ 2) M)
    (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (c : CrossingPath R.triangulation.side 2),
    ℓ.IsParametrisation ζ ∧ c.IsLoopCrossingSequence ζ :=
  ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _, AnnulusModel.realisation,
    TestLoops.core, TestLoops.isLoopCrossingSequence_corePath.choose, TestLoops.corePath,
    TestLoops.isLoopCrossingSequence_corePath.choose_spec⟩

/-- The loop that runs twice round the annulus crosses itself; its crossing sequence crosses
each of the two arcs twice, as the band of the bracelet does. -/
theorem exists_selfCrossing_sequence : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}))
    (c : CrossingPath R.triangulation.side 4),
    c.IsLoopCrossingSequence ζ ∧ c.FollowsLoop ζ ∧ ¬ Function.Injective ζ ∧ c.label 0 = c.label 2 ∧
      c.label 1 = c.label 3 ∧ c.label 0 ≠ c.label 1 :=
  ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _, AnnulusModel.realisation,
    TestLoops.turned 2, TestLoops.twicePath,
    ⟨⟨_, .refl _, TestLoops.followsLoop_twicePath⟩,
      fun _ _ ⟨_, hη, h⟩ => (TestLoops.followsLoop_twicePath.length_eq h hη).le⟩,
    TestLoops.followsLoop_twicePath, TestLoops.not_injective_turned, rfl, rfl,
    show (0 : Fin 2) ≠ 1 by decide⟩

/-- All crossing sequences of one loop have the same number of crossings. -/
theorem crossings_eq {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type}
    {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d d' : ℕ}
    {c : CrossingPath R.triangulation.side d} {c' : CrossingPath R.triangulation.side d'}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (h : c.IsLoopCrossingSequence ζ)
    (h' : c'.IsLoopCrossingSequence ζ) : d = d' :=
  le_antisymm (h.2 d' c' h'.1) (h'.2 d c h.1)

/-- On a compact connected Hausdorff surface all closed paths followed by loops homotopic to one
loop have the same number of crossings: a loop that follows a path is already in minimal
position, and that path is a crossing sequence. -/
theorem crossings_eq_of_followsLoop {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type}
    {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d d' : ℕ}
    {c : CrossingPath R.triangulation.side d} {c' : CrossingPath R.triangulation.side d'}
    {ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hh : ζ.Homotopic ζ') (h : c.FollowsLoop ζ)
    (h' : c'.FollowsLoop ζ') : d = d' ∧ c.IsLoopCrossingSequence ζ :=
  ⟨h.length_eq h' hh, ⟨ζ, .refl _, h⟩, fun _ _ ⟨_, hη, h''⟩ => (h.length_eq h'' hη).le⟩

/-- Homotopic loops have the same crossing sequences. -/
theorem isLoopCrossingSequence_congr {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type}
    {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}
    {c : CrossingPath R.triangulation.side d}
    {ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hh : ζ.Homotopic ζ')
    (h : c.IsLoopCrossingSequence ζ) : c.IsLoopCrossingSequence ζ' := by
  have key : ∀ {a b : C(Circle, {x : S // x ∉ (↑M : Set S)})}, a.Homotopic b → ∀ (n : ℕ)
      (p : CrossingPath R.triangulation.side n),
      (∃ η, a.Homotopic η ∧ p.FollowsLoop η) → ∃ η, b.Homotopic η ∧ p.FollowsLoop η :=
    fun hab _ _ ⟨η, hη, hp⟩ => ⟨η, hab.symm.trans hη, hp⟩
  exact ⟨key hh _ _ h.1, fun d' c' h' => h.2 d' c' (key hh.symm _ _ h')⟩

/-- The path with one crossing of each arc is a crossing sequence of the core and not of the loop
twice round, and no loop freely homotopic to the latter follows it. -/
theorem exists_follows_other_loop : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)}))
    (c : CrossingPath R.triangulation.side 2), c.IsLoopCrossingSequence ζ ∧
      ¬ c.IsLoopCrossingSequence ζ' ∧ ¬ c.FollowsLoop ζ' := by
  obtain ⟨ζ, -, h⟩ := TestLoops.isLoopCrossingSequence_corePath
  exact ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _, AnnulusModel.realisation,
    ζ, TestLoops.turned 2, TestLoops.corePath, h,
    fun ⟨⟨_, hη, h'⟩, _⟩ => absurd (TestLoops.followsLoop_twicePath.length_eq h' hη) (by norm_num),
    fun h' => absurd (TestLoops.followsLoop_twicePath.length_eq h' (.refl _)) (by norm_num)⟩

/-- A path is followed by the loop itself, not by its homotopy class: of two freely homotopic
circles round the annulus the middle one follows the path across the two arcs, and the one pushed
onto the boundary does not. -/
theorem exists_homotopic_not_followed : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)}))
    (c : CrossingPath R.triangulation.side 2),
    ζ.Homotopic ζ' ∧ c.FollowsLoop ζ ∧ ¬ c.FollowsLoop ζ' :=
  ⟨_, _, _, _, _, _, _, AnnulusModel.realisation, TestLoops.turned 1, TestLoops.touching,
    TestLoops.corePath, TestLoops.homotopic_turned_touching, TestLoops.followsLoop_corePath,
    TestLoops.not_followsLoop_touching⟩

/-- Where on the circle the parametrisation starts does not matter. -/
theorem followsLoop_turn : ∀ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (d : ℕ) (c : CrossingPath R.triangulation.side d)
    (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (a : ℝ),
    c.FollowsLoop ζ → c.FollowsLoop (ζ.comp (ContinuousMap.mulLeft (Circle.exp a))) := by
  rintro S _ _ _ o M T R d c ζ a ⟨hcl, θ, t, h, hP, hrest⟩
  refine ⟨hcl, θ - a, t, h, ?_, hrest⟩
  have e : (fun s => (ζ.comp (ContinuousMap.mulLeft (Circle.exp a))
      (Circle.exp (θ - a + 2 * Real.pi * s))).1) =
      fun s => (ζ (Circle.exp (θ + 2 * Real.pi * s))).1 := funext fun s => by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mulLeft, ← Circle.exp_add]
    ring_nf
  rw [e]
  exact hP

open Surface.CutExamples Skein.AnnulusTriangles in
/-- A loop has the direction of the path that it follows: the middle circle of the annulus, started
in the first triangle, runs across the arc `0` and then the arc `1` in one direction, and not in the
other one. -/
theorem followsLoop_direction
    (ζ : C(Circle, {x : Surface.CutExamples.Annulus // x ∉ (↑AnnulusModel.marked : Set _)}))
    (hζ : ∀ s : ℝ, (ζ (Circle.exp (2 * Real.pi * s))).1 = point !₂[1 / 4 + s, 1 / 2]) :
    let c : CrossingPath AnnulusModel.realisation.triangulation.side 2 := AnnulusBand.band 0
    c.FollowsLoop ζ ∧ ¬ c.FollowsLoop (ζ.comp ⟨fun z => z⁻¹, continuous_inv⟩) := by
  have hsurj : ∀ z : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z := fun z =>
    ⟨Complex.arg z / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  obtain rfl : ζ = TestLoops.turned 1 := ContinuousMap.ext fun z => by
    obtain ⟨s, rfl⟩ := hsurj z
    refine Subtype.ext ((hζ s).trans ?_)
    rw [TestLoops.turned_exp, Nat.cast_one, one_mul, TestLoops.coreLine]
  exact ⟨TestLoops.followsLoop_corePath, TestLoops.not_followsLoop_of_homotopic_inv (.refl _)⟩

/-- A crossing sequence has the direction of its loop: that of the middle circle of the annulus is
none of the same circle run through backwards. -/
theorem exists_crossingSequence_not_reversed : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}))
    (c : CrossingPath R.triangulation.side 2), c.IsLoopCrossingSequence ζ ∧
      ¬ c.IsLoopCrossingSequence (ζ.comp ⟨fun z => z⁻¹, continuous_inv⟩) :=
  ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _, AnnulusModel.realisation,
    TestLoops.turned 1, TestLoops.corePath,
    ⟨⟨_, .refl _, TestLoops.followsLoop_corePath⟩,
      fun _ _ ⟨_, hη, h⟩ => (TestLoops.followsLoop_corePath.length_eq h hη).le⟩,
    fun ⟨⟨_, hη, h⟩, _⟩ => TestLoops.not_followsLoop_of_homotopic_inv hη h⟩

/-- A loop that follows a path is not contractible; so in the annulus, where the middle circle
follows one, no constant loop follows any. -/
theorem contractible_follows_none : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}))
    (c : CrossingPath R.triangulation.side 2), c.FollowsLoop ζ ∧
      ∀ (d : ℕ) (c' : CrossingPath R.triangulation.side d)
        (ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})), c'.FollowsLoop ζ' → ¬ ζ'.Nullhomotopic :=
  ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _, AnnulusModel.realisation,
    TestLoops.turned 1, TestLoops.corePath, TestLoops.followsLoop_corePath,
    fun _ _ _ h => h.not_nullhomotopic⟩

/-- The middle circle follows the path across the two arcs in one turn, without repeating a
point. -/
theorem exists_simple_follows : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S) (_ : T2Space S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}))
    (c : CrossingPath R.triangulation.side 2), c.FollowsLoop ζ ∧ Function.Injective ζ :=
  ⟨_, _, _, _, inferInstance, _, _, _, AnnulusModel.realisation, TestLoops.turned 1,
    TestLoops.corePath, TestLoops.followsLoop_corePath, TestLoops.injective_turned_one⟩

/-- The crossing sequence of the core meets each of the two arcs once; the closed path twice
round, that of the bracelet, is run around by no curve homotopic to the core. -/
theorem twice_round_not_followed : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}))
    (c : CrossingPath R.triangulation.side 2) (c' : CrossingPath R.triangulation.side 4),
    c.IsLoopCrossingSequence ζ ∧ Function.Injective c.label ∧ c'.IsClosed ∧
      ¬ c'.FollowsLoop ζ := by
  obtain ⟨ζ, -, h⟩ := TestLoops.isLoopCrossingSequence_corePath
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _,
    AnnulusModel.realisation, ζ, TestLoops.corePath, TestLoops.twicePath, h, ?_,
    TestLoops.followsLoop_twicePath.1, fun h' => ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [TestLoops.corePath, AnnulusBand.band, AnnulusBand.labels]
  · obtain ⟨η, hη, hf⟩ := h.1
    exact absurd (h'.length_eq hf hη) (by norm_num)

section Meeting

open Surface Filter Topology

/-- A curve given on a piece by a map into a closed triangle is given by it at an end of the piece
too, if that point is no corner. -/
theorem eq_of_mem_closure {S : Type} [TopologicalSpace S] [T2Space S] {f : idealTriangle → S}
    (hf : Continuous f) {g : ℝ → S} {k : ℝ → Fin 3 → ℝ} {a b e : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hk : ContinuousOn k (Icc a b)) (he : e ∈ Icc a b)
    (hpos : ∃ i j, i ≠ j ∧ 0 < k e i ∧ 0 < k e j)
    (hin : ∀ s ∈ Ioo a b, ∃ hx : k s ∈ idealTriangle, f ⟨k s, hx⟩ = g s) :
    ∃ hx : k e ∈ idealTriangle, f ⟨k e, hx⟩ = g e := by
  have hcl : e ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  have hK : IsClosed {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = 1} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨h0, hsum⟩ : (∀ i, 0 ≤ k e i) ∧ k e 0 + k e 1 + k e 2 = 1 := by
    refine closure_minimal ?_ hK ((hk.mono (closure_Ioo hab.ne).le).image_closure ⟨e, hcl, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hx, -⟩ := hin s hs
    exact ⟨(mem_idealTriangle_iff.1 hx).1, (mem_idealTriangle_iff.1 hx).2.1⟩
  have hx : k e ∈ idealTriangle := mem_idealTriangle_iff.2 ⟨h0, hsum, fun i hi => by
    obtain ⟨p, q, hpq, hp, hq⟩ := hpos
    have h1 := h0 0
    have h2 := h0 1
    have h3 := h0 2
    fin_cases i <;> fin_cases p <;> fin_cases q <;> simp at hi hpq hp hq <;> linarith⟩
  refine ⟨hx, ?_⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hcg : Tendsto g (𝓝[Ioo a b] e) (𝓝 (g e)) :=
    (hg e he).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  classical
  let k' : ℝ → idealTriangle := fun s => if h : k s ∈ idealTriangle then ⟨k s, h⟩ else ⟨k e, hx⟩
  have hk' : Tendsto k' (𝓝[Ioo a b] e) (𝓝 ⟨k e, hx⟩) := by
    rw [tendsto_subtype_rng]
    refine ((hk e he).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [k', (hin s hs).choose]
  refine tendsto_nhds_unique ((hf.tendsto _).comp hk') (hcg.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨hx', e'⟩ := hin s hs
  simp [k', hx', e']

/-- A loop meets the arcs and the boundary only where it crosses an arc: it has as many points on
them as the path that it follows has crossings. So it is not cut at a point of an arc. -/
theorem followsLoop_ncard {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    {ι : Type} {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}
    {c : CrossingPath R.triangulation.side d} {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (h : c.FollowsLoop ζ) :
    {z : Circle | ∃ e, ζ z ∈ R.triangulation.edgeSet e}.ncard = d := by
  obtain ⟨-, θ, t, h, ⟨hg, ht, ht0, htl, hh, hin, hside⟩, -, hpos⟩ := h
  let G : ℝ → Circle := fun s => Circle.exp (θ + 2 * Real.pi * s)
  have hF : ∀ f, Continuous fun x => (R.triangulation.faceMap f x).1 := fun f =>
    continuous_subtype_val.comp (R.triangulation.continuous_faceMap f)
  have hI : ∀ j, t j ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨ht0 ▸ ht.monotone (Fin.zero_le _), htl ▸ ht.monotone (Fin.le_last _)⟩
  have hend : ∀ (j : Fin (d + 1)), ∀ s ∈ Icc (t j.castSucc) (t j.succ),
      (∃ i i', i ≠ i' ∧ 0 < h j s i ∧ 0 < h j s i') →
      ∃ hx : h j s ∈ idealTriangle, R.triangulation.faceMap (c.face j) ⟨h j s, hx⟩ = ζ (G s) := by
    intro j s hs hp
    obtain ⟨hx, e⟩ := eq_of_mem_closure (hF (c.face j)) (ht Fin.castSucc_lt_succ)
      (hg.mono (Icc_subset_Icc (hI _).1 (hI _).2)) (hh j) hs hp
      fun s hs => (hin j s hs).imp fun _ h => h.2
    exact ⟨hx, Subtype.ext e⟩
  -- points inside a triangle are off the arcs
  have hoff : ∀ (j : Fin (d + 1)), ∀ s ∈ Icc (t j.castSucc) (t j.succ), (∀ i, 0 < h j s i) →
      ¬ ∃ e, ζ (G s) ∈ R.triangulation.edgeSet e := by
    rintro j s hs hp ⟨e, f, k, x, -, hk, hx⟩
    obtain ⟨hy, e'⟩ := hend j s hs ⟨0, 1, by decide, hp 0, hp 1⟩
    obtain ⟨-, rfl⟩ := R.triangulation.eq_of_faceMap_eq_of_pos hp (e'.trans hx.symm)
    exact (hp (k + 2)).ne' hk
  have hset : {z : Circle | ∃ e, ζ z ∈ R.triangulation.edgeSet e} =
      range fun j : Fin d => G (t j.castSucc.succ) := by
    refine subset_antisymm (fun z hz => ?_) ?_
    · set s : ℝ := Int.fract ((Complex.arg (z : ℂ) - θ) / (2 * Real.pi)) with hs
      have hGs : G s = z := by
        conv_rhs => rw [← Circle.exp_arg z]
        refine Circle.exp_eq_exp.2 ⟨-⌊(Complex.arg (z : ℂ) - θ) / (2 * Real.pi)⌋, ?_⟩
        rw [hs, ← Int.self_sub_floor]
        push_cast
        field_simp
        ring
      have hs0 : 0 ≤ s := Int.fract_nonneg _
      have hs1 : s < 1 := Int.fract_lt_one _
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => t i ≤ s) id
        ⟨0, by simpa [ht0] using hs0⟩
      replace hi : t i ≤ s := (Finset.mem_filter.1 hi).2
      obtain ⟨j, rfl⟩ : ∃ j, Fin.castSucc j = i :=
        Fin.exists_castSucc_eq.2 fun e => by rw [e, htl] at hi; linarith
      have hj : s < t j.succ := not_le.1 fun h' =>
        absurd (hmax j.succ (by simpa using h')) (not_le.2 Fin.castSucc_lt_succ)
      rw [← hGs] at hz ⊢
      rcases eq_or_lt_of_le hi with e | hlt
      · induction j using Fin.cases with
        | zero => exact absurd hz (hoff 0 s ⟨hi, hj.le⟩ (by
            rwa [show s = 0 from e.symm.trans ht0]))
        | succ j => exact ⟨j, by rw [← e]; rfl⟩
      · exact absurd hz (hoff j s ⟨hi, hj.le⟩ (hin j s ⟨hlt, hj⟩).choose_spec.1)
    · rintro _ ⟨j, rfl⟩
      obtain ⟨h0, h1, h2⟩ := (hside j).1
      obtain ⟨hx, e⟩ := hend j.castSucc _ ⟨(ht Fin.castSucc_lt_succ).le, le_rfl⟩
        ⟨c.exit j, c.exit j + 1, by simp, h1, h2⟩
      exact ⟨_, _, c.exit j, ⟨_, hx⟩, rfl, h0, e⟩
  have hinj : Function.Injective fun j : Fin d => G (t j.castSucc.succ) := by
    intro a b e
    have h0 : ∀ j : Fin d, 0 < t j.castSucc.succ ∧ t j.castSucc.succ < 1 := fun j =>
      ⟨ht0 ▸ ht (Fin.succ_pos _),
        htl ▸ ht (by rw [Fin.succ_castSucc]; exact Fin.castSucc_lt_last _)⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have hm' : t a.castSucc.succ = t b.castSucc.succ + m :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have h1 : (m : ℝ) < 1 := by linarith [(h0 a).2, (h0 b).1]
    have h2 : (-1 : ℝ) < m := by linarith [(h0 a).1, (h0 b).2]
    obtain rfl : m = 0 := by
      have : m < 1 := by exact_mod_cast h1
      have : -1 < m := by exact_mod_cast h2
      omega
    have := ht.injective (by simpa using hm')
    simpa using this
  rw [hset, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

/-- In the annulus the closed path across the two arcs is followed, and only by loops that meet the
arcs and the boundary in two points: a loop that also touches an arc follows no path. -/
theorem exists_meets_twice : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S)
    (T : Fin 2 → Arc (𝓡∂ 2) M) (R : Realisation o T) (c : CrossingPath R.triangulation.side 2),
    (∃ ζ, c.FollowsLoop ζ) ∧ ∀ ζ, c.FollowsLoop ζ →
      {z : Circle | ∃ e, ζ z ∈ R.triangulation.edgeSet e}.ncard = 2 :=
  ⟨_, _, _, _, inferInstance, inferInstance, _, _, _, AnnulusModel.realisation, TestLoops.corePath,
    ⟨_, TestLoops.followsLoop_corePath⟩, fun _ => followsLoop_ncard⟩

end Meeting

end MarkedSurface.LoopTest

end
