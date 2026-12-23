import Canon.Lemmas.Published5.StringNet.CentreProjector
import Canon.Lemmas.Published5.StringNet.CrossingGraph

/-!
# The class of a loop that crosses a strand

## Main results

* `Published5.StringNet.mk_crossingGraph`: the loop around the annulus that crosses a strand
  coloured by an object of the Drinfeld centre, as a morphism of boundary values.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  (Y : DrinfeldCenter C) (X : C)

/-- A point of the graph is on the vertical strand or on the loop. -/
theorem exists_of_mem_support_crossingData {x : Cylinder} (hx : x ∈ (crossingData Y X).support) :
    (∃ y, x = proj ⟨0, y⟩) ∨ x.2 = 1 / 2 := by
  rcases hx with ⟨v, rfl⟩ | hx
  · obtain ⟨y, -, h⟩ := exists_vertex_crossingData Y X v
    exact .inl ⟨y, h⟩
  · obtain ⟨e, t, -, rfl⟩ := mem_iUnion.1 hx
    match e with
    | ⟨0, _⟩ => exact .inl ⟨_, rfl⟩
    | ⟨1, _⟩ => exact .inl ⟨_, rfl⟩
    | ⟨2, _⟩ => exact .inr rfl

/-- After half a turn the loop is alone in front. -/
theorem isBar_crossingData : IsBar (mapData (rotation (1 / 2)) (crossingData Y X)) (-1 / 4) (1 / 4)
    X := by
  have hrot : ∀ x ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ y y',
      proj ⟨x, y⟩ ≠ rotation (1 / 2) (proj ⟨0, y'⟩) := by
    intro x hx y y' h
    rw [rotation_proj] at h
    obtain ⟨m, hm⟩ := (proj_eq_iff.1 h).1
    have hm : x - 1 / 2 = m := by simpa using hm
    have h1 : (m : ℝ) < (0 : ℤ) := by rw [← hm]; push_cast; linarith [hx.2]
    have h2 : ((-1 : ℤ) : ℝ) < m := by rw [← hm]; push_cast; linarith [hx.1]
    norm_cast at h1 h2
    omega
  refine ⟨⟨(2 : Fin 3), fun u => 1 / 4 + u / 2, rfl, fun s _ t _ h => by simp only; linarith,
    by fun_prop, fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun u hu => ?_⟩,
    fun x hx y h => ?_, fun x hx y v h => ?_⟩
  · change rotation (1 / 2) (proj ⟨1 / 4 + u / 2, 1 / 2⟩) = _
    rw [rotation_proj]
    exact proj_eq_iff.2 ⟨⟨1, by simp; ring⟩, by simp⟩
  · rw [support_mapData] at h
    obtain ⟨p, hp, h⟩ := h
    rcases exists_of_mem_support_crossingData Y X hp with ⟨y', rfl⟩ | hp
    · exact absurd h.symm (hrot x hx y y')
    · exact (congrArg Prod.snd h).symm.trans hp
  · obtain ⟨y', -, hv⟩ := exists_vertex_crossingData Y X v
    exact hrot x hx y y' (h.symm.trans (congrArg (rotation (1 / 2)) hv))

/-- The annulus around the crossing. -/
theorem isStar_crossingData : (crossingData Y X).IsStar (patch (-1 / 4) (1 / 4) 0 1) unitSquare
    (1 : Fin 3) squareCentre [⟨1 / 2, 0⟩, ⟨1, 1 / 2⟩, ⟨1 / 2, 1⟩, ⟨0, 1 / 2⟩] := by
  have hp : ∀ z : ℂ, patch (-1 / 4) (1 / 4) 0 1 z =
      proj ⟨-1 / 4 + 1 / 2 * z.re, z.im⟩ := fun z => by
    rw [patch_apply]
    norm_num
  have hfr : ∀ z ∈ unitSquare, z ∉ openUnitSquare → z ∈ frontier unitSquare := fun z h h' =>
    ⟨subset_closure h, by rwa [interior_unitSquare]⟩
  have hψ : ∀ κ : ℝ, 1 ≤ κ → ∀ g : ℝ → Cylinder, ∀ w : ℂ, (∀ t, g (t / κ) =
      proj ⟨-1 / 4 + 1 / 2 * (1 / 2 + t * (w.re - 1 / 2)), 1 / 2 + t * (w.im - 1 / 2)⟩) →
      ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
        MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, g (ψ t) =
          patch (-1 / 4) (1 / 4) 0 1 ((1 - t : ℝ) * squareCentre + (t : ℝ) * w) := by
    intro κ hκ g w hg
    have hκ' : 0 < κ := by linarith
    refine ⟨fun t => t / κ, zero_div _, fun s _ t _ h => div_lt_div_of_pos_right h hκ',
      by fun_prop, fun t ht => ⟨div_nonneg ht.1 hκ'.le, (div_le_one hκ').2 (ht.2.trans hκ)⟩,
      fun t ht => (hg t).trans ?_⟩
    rw [hp]
    congr 1
    apply Complex.ext <;> simp [squareCentre] <;> ring
  have hseg : ∀ (w : ℂ) (b : ℝ), b ∈ Icc (0 : ℝ) 1 →
      proj ⟨-1 / 4 + 1 / 2 * (1 / 2 + b * (w.re - 1 / 2)), 1 / 2 + b * (w.im - 1 / 2)⟩ ∈
        patch (-1 / 4) (1 / 4) 0 1 '' segment ℝ squareCentre w := by
    intro w b hb
    refine ⟨squareCentre + b • (w - squareCentre), segment_eq_image' ℝ squareCentre w ▸
      mem_image_of_mem _ hb, ?_⟩
    rw [hp]
    congr 1
    apply Complex.ext <;> simp [squareCentre]
  refine ⟨squareCentre_mem_interior, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      exact hfr _ ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ fun h => by
        first
        | exact lt_irrefl _ h.1.1
        | exact lt_irrefl _ h.1.2
        | exact lt_irrefl _ h.2.1
        | exact lt_irrefl _ h.2.2
  · rw [hp]
    change proj ⟨0, 1 / 2⟩ = _
    congr 1
    apply Complex.ext <;> norm_num [squareCentre]
  · intro i a z ha hz
    match i with
    | 0 =>
      obtain rfl : ((1 : Fin 3), true) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine hψ 3 (by norm_num) _ _ fun t => ?_
      change proj ⟨0, 1 / 2 - 3 / 2 * (t / 3)⟩ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    | 1 =>
      obtain rfl : ((2 : Fin 3), true) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine hψ 4 (by norm_num) _ _ fun t => ?_
      change proj ⟨t / 4, 1 / 2⟩ = _
      congr 1
      apply Complex.ext <;> simp
      ring
    | 2 =>
      obtain rfl : ((0 : Fin 3), false) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine hψ 3 (by norm_num) _ _ fun t => ?_
      change proj ⟨0, 2 - 3 / 2 * (1 - t / 3)⟩ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    | 3 =>
      obtain rfl : ((2 : Fin 3), false) = a := Option.some.inj ha
      obtain rfl := Option.some.inj hz
      refine hψ 4 (by norm_num) _ _ fun t => ?_
      change proj ⟨1 - t / 4, 1 / 2⟩ = _
      exact proj_eq_iff.2 ⟨⟨1, by simp; ring⟩, by simp⟩
    | i + 4 => simp at hz
  · intro w hw
    obtain ⟨z, hz, h⟩ := hw
    rw [hp] at h
    match w with
    | ⟨0, _⟩ =>
      have h : z.im = 2 := (proj_eq_iff.1 h).2
      linarith [hz.2.2]
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ =>
      have h : z.im = -1 := (proj_eq_iff.1 h).2
      linarith [hz.2.1]
  · intro e t ht he
    obtain ⟨z, hz, h⟩ := he
    have h1 := ht.1
    have h2 := ht.2
    rw [hp] at h
    match e with
    | ⟨0, _⟩ =>
      have h : z.im = 2 - 3 / 2 * t := (proj_eq_iff.1 h).2
      refine ⟨⟨1 / 2, 1⟩, by simp, ?_⟩
      convert hseg ⟨1 / 2, 1⟩ (3 - 3 * t) ⟨by linarith, by linarith [hz.2.2]⟩ using 1
      change proj ⟨0, 2 - 3 / 2 * t⟩ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    | ⟨1, _⟩ =>
      have h : z.im = 1 / 2 - 3 / 2 * t := (proj_eq_iff.1 h).2
      refine ⟨⟨1 / 2, 0⟩, by simp, ?_⟩
      convert hseg ⟨1 / 2, 0⟩ (3 * t) ⟨by linarith, by linarith [hz.2.1]⟩ using 1
      change proj ⟨0, 1 / 2 - 3 / 2 * t⟩ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    | ⟨2, _⟩ =>
      obtain ⟨m, hm⟩ := (proj_eq_iff.1 h).1
      replace hm : -1 / 4 + 1 / 2 * z.re - t = m := hm
      have h3 := hz.1.1
      have h4 := hz.1.2
      have h5 : (m : ℝ) < (1 : ℤ) := by rw [← hm]; push_cast; linarith
      have h6 : ((-2 : ℤ) : ℝ) < m := by rw [← hm]; push_cast; linarith
      norm_cast at h5 h6
      obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
      · refine ⟨⟨1, 1 / 2⟩, by simp, ?_⟩
        push_cast at hm
        convert hseg ⟨1, 1 / 2⟩ (4 * t) ⟨by linarith, by linarith⟩ using 1
        change proj ⟨t, 1 / 2⟩ = _
        congr 1
        apply Complex.ext <;> simp
        ring
      · refine ⟨⟨0, 1 / 2⟩, by simp, ?_⟩
        push_cast at hm
        convert hseg ⟨0, 1 / 2⟩ (4 - 4 * t) ⟨by linarith, by linarith⟩ using 1
        change proj ⟨t, 1 / 2⟩ = _
        exact proj_eq_iff.2 ⟨⟨1, by simp; ring⟩, by simp⟩

variable [PivotalCategoryB C]

/-- The value around the crossing. -/
theorem isSquareValue_crossingData : IsSquareValue (crossingData Y X) (patch (-1 / 4) (1 / 4) 0 1)
    [((DrinfeldCenter.forget C).obj Y, true)] [(X, true)] [((DrinfeldCenter.forget C).obj Y, false)]
    [(X, false)] (crossColour Y X) := by
  set P := (DrinfeldCenter.forget C).obj Y with hP
  refine ⟨[⟨⟨1 / 2, 0⟩, (P, true)⟩], [⟨⟨1, 1 / 2⟩, (X, true)⟩], [⟨⟨1 / 2, 1⟩, (P, false)⟩],
    [⟨⟨0, 1 / 2⟩, (X, false)⟩], ?_, rfl, rfl, rfl, rfl, ?_⟩
  · constructor <;> simp <;> norm_num
  · exact HasValue.vertex (G := crossingData Y X) (1 : Fin 3) squareCentre rfl
      (isStar_crossingData Y X)

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C]

/-- **The class of the graph** is the loop that crosses the strand by the half-braiding. -/
theorem mk_crossingGraph : SpaceWithLegs.mk k (crossingGraph Y X) =
    centreLoop k (V := onePoint ((DrinfeldCenter.forget C).obj Y)) (Y := Y)
      (ρ_ ((DrinfeldCenter.forget C).obj Y)) X := by
  have hV : ∀ x ∈ (onePoint ((DrinfeldCenter.forget C).obj Y)).points,
      x.1 + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
    simp only [onePoint, List.mem_singleton, forall_eq]
    norm_num
  have hC := isUnitCentral_of_isFusion k C
  refine (LinearEquiv.eq_symm_apply (cutAnnulus k hC _ _)).2 ?_
  rw [cutAnnulus_eq k hC (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) hV hV, cutEquiv_mk']
  have hcut : IsCut (netEquiv (1 / 2) hV hV (crossingGraph Y X)) (-1 / 4) (1 / 4) X
      (crossColour Y X) := by
    have h := isSquareValue_rotation (1 / 2) (isSquareValue_crossingData Y X)
    rw [show (-1 / 4 + 1 / 2 : ℝ) = 1 / 4 by norm_num, show (1 / 4 + 1 / 2 : ℝ) = -1 / 4 + 1 by
      norm_num] at h
    exact ⟨isBar_crossingData Y X, h⟩
  have hbase : IsBase ((onePoint ((DrinfeldCenter.forget C).obj Y)).shift (1 / 2) hV)
      ((onePoint ((DrinfeldCenter.forget C).obj Y)).shift (1 / 2) hV) (1 / 4) := by
    constructor <;> norm_num [CircleValue.shift, onePoint]
  rw [hcut.toTube_eq k hC (by norm_num) (by norm_num) hbase]
  have hcast : ∀ {V : C} (e e' : V = V) (f : TensorCat.Tube.Hom k V V), homCast k e e' f = f :=
    fun _ _ _ => rfl
  exact (congrArg _ (congrArg (TensorCat.Tube.mk k X) (strandEquiv_crossColour k Y X rfl))).trans
    (hcast rfl rfl _)

end Published5.StringNet
