/-
The ribbon diagram of one coupon with ribbons from its top base to the top face of the cube.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCoupon
import Canon.RibbonGraph.Meridian

/-!
# A coupon with legs, drawn in the cube

For a sequence `U` of objects with signs and a morphism `f` from the unit object to the tensor
product of the objects, or their duals, the diagram of one coupon coloured by `f` with a vertical
ribbon from its top base to the top face for every term of `U`.

## Main definitions

* `Published5.CouponModel.diagram w U f`: the diagram, with the framing vectors `(w k, 0)`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Published5.CouponModel

/-- The place of a leg along the centre line of the square. -/
def place (n : ℕ) (k : ℕ) : ℝ :=
  (k + 2) / (n + 3)

/-- The places are in the open interval. -/
theorem place_mem {n : ℕ} (k : Fin n) :
    place n k ∈ Ioo (1 / ((n : ℝ) + 3)) ((n + 2) / (n + 3)) := by
  have h : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  exact ⟨div_lt_div_of_pos_right (by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ _)])
    (by positivity), div_lt_div_of_pos_right (by linarith) (by positivity)⟩

/-- The places are different. -/
theorem strictMono_place (n : ℕ) : StrictMono (place n) := fun i j h => by
  have h' : (i : ℝ) < j := Nat.cast_lt.2 h
  simp only [place]
  gcongr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of the top face. -/
def top (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (U : List (C × Bool)) : Boundary C where
  pts := range fun k : Fin U.length => ((1 / 2, place U.length k), (w k, 0), U[k].1, U[k].2)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨h1, h2⟩ := place_mem k
    have h3 : (0 : ℝ) < 1 / (U.length + 3) := by positivity
    have h4 : ((U.length : ℝ) + 2) / (U.length + 3) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    simp only [openSquare, mem_prod, mem_Ioo]
    exact ⟨by norm_num, by linarith, by linarith⟩
  framing_ne_zero := by
    rintro _ ⟨k, rfl⟩ h
    exact (hw k).ne' (congrArg Prod.fst h)
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [Fin.ext ((strictMono_place _).injective (congrArg Prod.snd h))]

/-- The objects contributed by the legs are the objects of the sequence or their duals. -/
theorem baseColour_crownGraph (U : List (C × Bool)) (c : Fin 1) :
    (crownGraph fun k : Fin U.length => U[k].2).baseColour (fun k => U[k].1) c true =
      tensorList (U.map fun u => if u.2 then u.1 else u.1ᘁ) := by
  refine congrArg tensorList (List.map_map.trans (Eq.trans (List.map_congr_left fun k _ => ?_)
    ((congrArg (List.map fun u : C × Bool => if u.2 then u.1 else u.1ᘁ)
      (List.map_get_finRange U)).symm.trans List.map_map).symm))
  simp [crownGraph, legColour, upward]

/-- The diagram of one coupon coloured by `f`, a rectangle of the centre plane between the heights
`1 / 4` and `1 / 2`, with a vertical ribbon from its top base to the top face for every term of
`U`. -/
def diagram (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (U : List (C × Bool))
    (f : 𝟙_ C ⟶ tensorList (U.map fun u => if u.2 then u.1 else u.1ᘁ)) :
    Diagram Boundary.empty (top w hw U) where
  graph := crownGraph fun k : Fin U.length => U[k].2
  colouring :=
    { ribbon := fun k => U[k].1
      coupon := fun c => f ≫ eqToHom (baseColour_crownGraph U c).symm }
  strand := fun k => vsegment (1 / 2, place U.length k) (1 / 2) 1
  framing := fun k _ => (w k, 0, 0)
  plaque := fun _ => flatPlaque (1 / 2, 1 / (U.length + 3), 1 / 4)
    ((U.length + 1) / (U.length + 3)) (1 / 4)
  boundary_covered := by
    intro top a ha
    cases top
    · exact absurd ha (Set.notMem_empty a)
    · obtain ⟨k, rfl⟩ := ha
      exact ⟨(k, true), (crownGraph_isFree_iff _ _).2 rfl, vsegment_level _ _ _ _⟩
  plaque_upward := fun _ q _ => by
    rw [fderiv_flatPlaque]
    norm_num
  strand_contDiff := fun _ => contDiff_vsegment _ _ _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := by
    intro k s _
    rw [deriv_vsegment]
    exact linearIndependent_vertical (v := (w k, 0)) (by simp [(hw k).ne']) (by norm_num)
  plaque_immersion := fun _ q _ =>
    fderiv_flatPlaque_injective _ (by positivity) (by norm_num) q
  annular_periodic := fun _ h => absurd h (by simp [crownGraph])
  strand_injective := by
    intro k j s s' _ _ h
    obtain rfl := Fin.ext ((strictMono_place _).injective (congrArg (fun z => z.2.1) h))
    exact ⟨rfl, Or.inl (vsegment_injective _ (by norm_num) h)⟩
  plaque_injective := fun c c' q q' _ _ h =>
    ⟨Subsingleton.elim (α := Fin 1) c c',
      flatPlaque_injective _ (by positivity) (by norm_num) h⟩
  strand_plaque := by
    intro k c s q hs hq h
    have h3 : 1 / 2 + (1 - 1 / 2) * s = 1 / 4 + 1 / 4 * q.2 := congrArg (fun z => z.2.2) h
    refine ⟨false, true, List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩, ?_, ?_⟩
    · simp only [level, Bool.false_eq_true, if_false]
      linarith [hs.1, hq.2.2]
    · simp only [level, if_true]
      linarith [hs.1, hq.2.2]
  legs_attached := by
    intro c top
    cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    refine ⟨(List.finRange U.length).map fun k : Fin U.length =>
      (((k : ℕ) : ℝ) + 1) / (U.length + 1), ?_, ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      refine (List.pairwise_lt_finRange _).imp fun {i j} h => ?_
      have h' : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
      gcongr
    · intro x hx
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      have h : ((k : ℕ) : ℝ) < U.length := Nat.cast_lt.2 k.2
      exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    · have key : List.Forall₂ (fun (b : Fin U.length × Bool) (x : ℝ) =>
          IsLegAt (vsegment (1 / 2, place U.length b.1) (1 / 2) 1) (fun _ => (w b.1, 0, 0))
            (flatPlaque (1 / 2, 1 / (U.length + 3), 1 / 4) ((U.length + 1) / (U.length + 3))
              (1 / 4)) b.2 true x)
          ((List.finRange U.length).map fun k => (k, false))
          ((List.finRange U.length).map fun k : Fin U.length =>
      (((k : ℕ) : ℝ) + 1) / (U.length + 1)) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro k _
        obtain ⟨h1, h2, -⟩ := isLegAt_vsegment_flatPlaque (1 / 2, place U.length k) (1 / 2) 1
          (1 / 2, 1 / ((U.length : ℝ) + 3), 1 / 4) (w := (U.length + 1) / (U.length + 3))
          (h := 1 / 4) (by positivity) (by norm_num) false true
          (((k : ℕ) + 1) / (U.length + 1)) rfl
          (by simp only [place]; field_simp; ring) (by norm_num [level]) (by norm_num [outward])
        refine ⟨h1, h2, ?_⟩
        rw [det3_fderiv_flatPlaque]
        have := hw k
        positivity
      exact key
  strand_mem_openCube := by
    intro k s hs h
    have h1 : s < 1 := lt_of_le_of_ne hs.2 (h true ((crownGraph_isFree_iff _ _).2 rfl))
    have hp := (top w hw U).mem_openSquare _ ⟨k, rfl⟩
    exact ⟨hp, by simp only [vsegment]; linarith [hs.1], by simp only [vsegment]; linarith⟩
  plaque_mem_openCube := fun _ q hq => by
    refine flatPlaque_mem_openCube ?_ ?_ hq
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      refine ⟨⟨by norm_num, by positivity, ?_⟩, by norm_num⟩
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg U.length : (0 : ℝ) ≤ _)]
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      refine ⟨⟨by norm_num, by positivity, ?_⟩, by norm_num⟩
      rw [← add_div, div_lt_one (by positivity)]
      linarith
  free_end := by
    rintro ⟨k, e⟩ hb
    obtain rfl : e = true := (crownGraph_isFree_iff _ _).1 hb
    refine ⟨true, _, ⟨k, rfl⟩, rfl, ?_, isVerticalEnd_vsegment (1 / 2, place U.length k) (w k, 0)
      (1 / 2) 1 true true (by simp [level])⟩
    show U[k].2 = ((true == U[k].2) == true)
    cases U[k].2 <;> rfl

/-- A point of the disc around a leg at the height `3 / 4`. -/
theorem discPoint_eq (n k : ℕ) (σ x y : ℝ) :
    ((1 / 2, place n k, 3 / 4) : ℝ × ℝ × ℝ) + x • ((0 : ℝ), 1 / 2 / ((n : ℝ) + 3), (0 : ℝ)) +
        y • (-σ / 2, (0 : ℝ), (0 : ℝ)) =
      (1 / 2 - σ * y / 2, place n k + x / 2 / (n + 3), 3 / 4) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
    ring
  · simp
    ring
  · simp

/-- The disc around a leg at the height `3 / 4` is a meridian disc. -/
theorem isMeridianDisc_diagram (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (U : List (C × Bool))
    (f : 𝟙_ C ⟶ tensorList (U.map fun u => if u.2 then u.1 else u.1ᘁ)) (k : Fin U.length) :
    (diagram w hw U f).IsMeridianDisc k (1 / 2, place U.length k, 3 / 4)
      (0, 1 / 2 / ((U.length : ℝ) + 3), 0) (-outward U[k].2 / 2, 0, 0) := by
  have hσ : outward U[k].2 ≠ 0 := by
    unfold outward
    split_ifs <;> norm_num
  have hn : ((U.length : ℝ) + 3) ≠ 0 := by positivity
  refine ⟨1 / 2, by norm_num, ?_, fun x y hxy hp => ?_, ?_⟩
  · change _ = vsegment (1 / 2, place U.length k) (1 / 2) 1 (1 / 2)
    simp only [vsegment]
    norm_num
  · rw [discPoint_eq] at hp
    rcases hp with hp | hp
    · obtain ⟨j, s, -, hs⟩ := mem_iUnion.1 hp
      have h1 : 1 / 2 = 1 / 2 - outward U[k].2 * y / 2 := congrArg Prod.fst hs
      have h2 : place U.length j = place U.length k + x / 2 / (U.length + 3) :=
        congrArg (fun z => z.2.1) hs
      have hy : y = 0 := by
        have : outward U[k].2 * y = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hσ
      subst hy
      have h3 : ((j : ℕ) : ℝ) = k + x / 2 := by
        simp only [place] at h2
        field_simp at h2
        linarith
      have h4 : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      have h5 : |(((j : ℕ) : ℝ)) - (k : ℕ)| < 1 := by
        rw [h3, add_sub_cancel_left, abs_div, abs_two]
        linarith
      have h6 : ((j : ℕ) : ℤ) - (k : ℕ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
      have h7 : ((j : ℕ) : ℝ) = (k : ℕ) := by exact_mod_cast sub_eq_zero.1 h6
      exact ⟨by linarith, rfl⟩
    · obtain ⟨c, q, hq, hs⟩ := mem_iUnion.1 hp
      have h1 : 1 / 4 + 1 / 4 * q.2 = 3 / 4 := congrArg (fun z => z.2.2) hs
      linarith [hq.2.2]
  · change 0 < det3 _ _ (outward U[k].2 • deriv (vsegment _ _ _) _)
    rw [deriv_vsegment]
    have h2 : outward U[k].2 * outward U[k].2 = 1 := by
      unfold outward
      split_ifs <;> norm_num
    refine lt_of_lt_of_eq (show 0 < 1 / 8 / ((U.length : ℝ) + 3) by positivity) ?_
    simp only [det3, Prod.smul_mk, smul_eq_mul]
    field_simp
    linear_combination (-8 : ℝ) * h2

end Published5.CouponModel
