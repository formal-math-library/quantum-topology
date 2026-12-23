/-
Links in the thickened torus as values of `Virtual.SurfaceLink`, with their projections, heights,
tangent vectors and crossings.  Support for tests and counter-proofs.
-/
import Canon.Virtual.SurfaceLink
import Canon.Lemmas.Virtual.ExampleShadows
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Virtual.SurfaceMap

/-!
# Pairs in the thickened torus  The surface is the torus `Circle × Circle` with its standard
orientation `Surface.torusOrientation`.

* `torusOrientation_pos`: for the standard orientation of the torus, the direction of the first
  circle followed by the direction of the second circle is positive: the orientation is the ray of
  a form of top degree that is positive on this pair; `torusOrientation_pos_exp` is the same for
  the velocities of the meridian and of the longitude;
* `hopfAt a b`: the link formed by the meridian at level `a` and the longitude at level `b`;
* `torusPair L h`: a link `L` with at least one component in the interior of the thickened torus,
  as a `Virtual.SurfaceLink`;
* `hopfPairAt a b`: the meridian at level `a` and the longitude at level `b`; `hopfPair` is the
  virtual Hopf link with the meridian above (levels two thirds and one third) and
  `hopfPairSwapped` the one with the longitude above;
* `meridianPair`: the meridian at level one half; `slowMeridianPair`: a knot over the meridian
  whose projection has a stationary point;
* `fanPair`: three circles parallel to the meridian, through the points `e^{i}`, `e^{2i}` and
  `e^{3i}` of the longitude and at level two thirds, over the longitude at level one third, with
  its three crossings `fanPair_cross_iff` and their signs `fanPair_pos`.

The lemmas read off projections, heights and tangent vectors, show that the projection of
`hopfPairAt a b` is regular, find its crossing, and show that at the crossing the direction of the
meridian followed by the direction of the longitude is a positive pair, while the longitude
followed by the meridian is not.
-/

open scoped Manifold
open Module

noncomputable section

namespace Virtual.Witnesses

attribute [local instance] finrank_real_complex_fact'

/-- The model vector space of the torus `Circle × Circle` has dimension two. -/
theorem finrank_torusModel :
    finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]

/-- The direction of the unit circle at the point `e^{is}` is the velocity of `t ↦ e^{it}` at
time `s`. -/
theorem circleTangent_exp_eq (s : ℝ) :
    (Surface.circleTangent (Circle.exp s) : EuclideanSpace ℝ (Fin 1)) =
      Manifold.circleExpVelocity s := by
  rw [Surface.circleTangent_exp, one_smul]

/-- At the point `(a, b)` of the torus, the standard orientation is the ray of a form of top
degree that is positive on the direction of the first circle at `a` followed by the direction of
the second circle at `b`. -/
theorem torusOrientation_pos (a b : Circle) :
    ∃ (ω : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))]→ₗ[ℝ] ℝ)
      (hω : ω ≠ 0), Surface.torusOrientation.toFun (a, b) = rayOfNeZero ℝ ω hω ∧
        0 < ω fun k => if (k : ℕ) = 0 then
          ((Surface.circleTangent a, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
          else (0, Surface.circleTangent b) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  set bA : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (Surface.circleFrame a).reindex (finCongr hn.symm) with hbA
  set bB : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (Surface.circleFrame b).reindex (finCongr hn.symm) with hbB
  set B := (bA.prod bB).reindex
    (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    with hB
  have ho : Surface.torusOrientation.toFun (a, b) = B.orientation :=
    Orientation.prod_basis_orientation bA bB
  refine ⟨B.det, B.det_ne_zero, ho, ?_⟩
  have hf : (fun k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) =>
      if (k : ℕ) = 0 then
        ((Surface.circleTangent a, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      else (0, Surface.circleTangent b)) = ⇑B := by
    funext k
    obtain ⟨x, rfl⟩ := (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))).surjective k
    rcases x with i | j
    · have hi : ((Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)) (Sum.inl i) : Fin _) : ℕ) = 0 := by
        have := i.isLt
        simp [Orientation.finSumFinrankEquiv]
        omega
      rw [if_pos hi, hB, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply]
      simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hbA]
      exact congrArg (fun v => (v, (0 : EuclideanSpace ℝ (Fin 1))))
        ((Basis.reindex_apply (Surface.circleFrame a) _ _).trans
          (Surface.circleFrame_apply a _)).symm
    · have hj : ((Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)) (Sum.inr j) : Fin _) : ℕ) ≠ 0 := by
        simp [Orientation.finSumFinrankEquiv]
      rw [if_neg hj, hB, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply]
      simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, hbB]
      exact congrArg (fun v => ((0 : EuclideanSpace ℝ (Fin 1)), v))
        ((Basis.reindex_apply (Surface.circleFrame b) _ _).trans
          (Surface.circleFrame_apply b _)).symm
  rw [hf, B.det_self]
  exact zero_lt_one

/-- For the standard orientation of the torus, the velocity of the meridian at time `s` followed
by the velocity of the longitude at time `t` is a positive pair at the point `(e^{is}, e^{it})`. -/
theorem torusOrientation_pos_exp (s t : ℝ) :
    ∃ (ω : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))]→ₗ[ℝ] ℝ)
      (hω : ω ≠ 0), Surface.torusOrientation.toFun (Circle.exp s, Circle.exp t) =
        rayOfNeZero ℝ ω hω ∧
        0 < ω fun k => if (k : ℕ) = 0 then
          ((Manifold.circleExpVelocity s, 0) :
            EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
          else (0, Manifold.circleExpVelocity t) := by
  obtain ⟨ω, hω, h1, h2⟩ := torusOrientation_pos (Circle.exp s) (Circle.exp t)
  rw [circleTangent_exp_eq, circleTangent_exp_eq] at h2
  exact ⟨ω, hω, h1, h2⟩

/-! ### Where the meridian and the longitude meet -/

/-- A parameter in `[0, 2π)` with `e^{is} = 1` is zero. -/
theorem eq_zero_of_circleExp_eq_one {s : ℝ} (h : Circle.exp s = 1) (h0 : 0 ≤ s)
    (h1 : s < 2 * Real.pi) : s = 0 := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have hpi := Real.pi_pos
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  rw [hm, hm0]
  simp

/-- The meridian and the longitude of the torus meet exactly at the point `(1, 1)`. -/
theorem torusMeridian_eq_torusLongitude_iff {s t : ℝ} :
    torusMeridian s = torusLongitude t ↔ Circle.exp s = 1 ∧ Circle.exp t = 1 := by
  unfold torusMeridian torusLongitude
  rw [Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

/-! ### The virtual Hopf link at arbitrary levels -/

/-- The levels of the two components: `a` for the meridian and `b` for the longitude. -/
def levelAt (a b : unitInterval) (i : Fin 2) : unitInterval := if i = 0 then a else b

theorem levelAt_injective {a b : unitInterval} (hab : a ≠ b) :
    Function.Injective (levelAt a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd h hab | exact absurd h.symm hab

/-- The link in the thickened torus formed by the meridian at level `a` and the longitude at
level `b`, for two different levels.  It is the virtual Hopf link; the meridian is its upper
component when `b < a`. -/
def hopfAt (a b : unitInterval) (hab : a ≠ b) :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 2 :=
  shadowLink hopfShadow (fun i _ => levelAt a b i)
    (fun i => by fin_cases i; exacts [contMDiff_torusMeridian, contMDiff_torusLongitude])
    (fun _ => contMDiff_const)
    (fun i => by fin_cases i; exacts [periodic_torusMeridian, periodic_torusLongitude])
    (fun _ _ => rfl)
    (fun i t => by
      fin_cases i
      exacts [Or.inl (mfderiv_torusMeridian_ne_zero t), Or.inl (mfderiv_torusLongitude_ne_zero t)])
    (fun i j s t h hh => by
      have hij : i = j := levelAt_injective hab hh
      subst hij
      refine ⟨rfl, ?_⟩
      fin_cases i
      exacts [torusMeridian_inj h, torusLongitude_inj h])

/-- The thickened torus, with its standard orientation, and a link with at least one component in
its interior. -/
def torusPair {n : ℕ}
    (L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) (n + 1))
    (h : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  model := (𝓡 1).prod (𝓡 1)
  finrank_eq := finrank_torusModel
  S := Circle × Circle
  orientation := Surface.torusOrientation
  n := n + 1
  link := L
  mem_interior := h
  meets := fun x => ⟨0, 0, by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _⟩

/-- The meridian of the torus at level `a` and the longitude at level `b`, two different levels
strictly between `0` and `1`. -/
def hopfPairAt (a b : unitInterval) (hab : a ≠ b) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1) : SurfaceLink :=
  torusPair (hopfAt a b hab) fun i _ => by
    fin_cases i
    exacts [ha, hb]

/-- The virtual Hopf link: the meridian of the torus at level two thirds over the longitude at
level one third. -/
def hopfPair : SurfaceLink :=
  hopfPairAt twoThirds third third_ne_twoThirds.symm twoThirds_mem_Ioo third_mem_Ioo

/-- The virtual Hopf link with the other component on top: the meridian at level one third under
the longitude at level two thirds. -/
def hopfPairSwapped : SurfaceLink :=
  hopfPairAt third twoThirds third_ne_twoThirds third_mem_Ioo twoThirds_mem_Ioo

/-- The meridian of the torus at level one half. -/
def meridianPair : SurfaceLink :=
  torusPair torusMeridianLink fun _ _ => half_mem_Ioo

/-- A knot over the meridian of the torus whose projection has a stationary point. -/
def slowMeridianPair : SurfaceLink :=
  torusPair slowMeridianLink slowMeridianLink_mem_interior

section Hopf

variable (a b : unitInterval) (hab : a ≠ b) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
  (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1)

/-- The projection of the meridian and the longitude at two different levels is regular: the two
curves are immersed and meet transversally. -/
theorem hopfPairAt_isRegular : (hopfPairAt a b hab ha hb).IsRegular := by
  refine ⟨?_, ?_, ?_⟩
  · intro (i : Fin 2) t
    fin_cases i
    · exact mfderiv_apply_one_ne_zero (mfderiv_torusMeridian_ne_zero t)
    · exact mfderiv_apply_one_ne_zero (mfderiv_torusLongitude_ne_zero t)
  · intro (i : Fin 2) (j : Fin 2) (k : Fin 2) s t u _ _
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · intro (i : Fin 2) (j : Fin 2) s t _ hh
    fin_cases i <;> fin_cases j
    · exact absurd rfl hh
    · exact linearIndependent_pair_congr
        (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        (mfderiv_torusMeridian_apply_one s) (mfderiv_torusLongitude_apply_one t)
        (linearIndependent_pair_fst (Manifold.circleExpVelocity_ne_zero s)
          (Manifold.circleExpVelocity_ne_zero t))
    · exact linearIndependent_pair_congr
        (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        (mfderiv_torusLongitude_apply_one s) (mfderiv_torusMeridian_apply_one t)
        (linearIndependent_pair_snd (Manifold.circleExpVelocity_ne_zero s)
          (Manifold.circleExpVelocity_ne_zero t))
    · exact absurd rfl hh

/-- If the meridian lies above the longitude, the only crossing with parameters in `[0, 2π)` has
the meridian at time `0` over the longitude at time `0`. -/
theorem hopfPairAt_cross_iff_of_lt (hba : (b : ℝ) < a) (i j : Fin 2) {s t : ℝ} (hs : 0 ≤ s)
    (hs' : s < 2 * Real.pi) (ht : 0 ≤ t) (ht' : t < 2 * Real.pi) :
    ((hopfPairAt a b hab ha hb).proj i s = (hopfPairAt a b hab ha hb).proj j t ∧
        (hopfPairAt a b hab ha hb).height j t < (hopfPairAt a b hab ha hb).height i s) ↔
      i = 0 ∧ j = 1 ∧ s = 0 ∧ t = 0 := by
  constructor
  · rintro ⟨hp, hh⟩
    fin_cases i <;> fin_cases j
    · exact absurd hh (lt_irrefl _)
    · obtain ⟨h1, h2⟩ := torusMeridian_eq_torusLongitude_iff.1 hp
      exact ⟨rfl, rfl, eq_zero_of_circleExp_eq_one h1 hs hs',
        eq_zero_of_circleExp_eq_one h2 ht ht'⟩
    · exact absurd hh (not_lt.2 hba.le)
    · exact absurd hh (lt_irrefl _)
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, hba⟩
    exact torusMeridian_eq_torusLongitude_iff.2 ⟨Circle.exp_zero, Circle.exp_zero⟩

/-- If the longitude lies above the meridian, the only crossing with parameters in `[0, 2π)` has
the longitude at time `0` over the meridian at time `0`. -/
theorem hopfPairAt_cross_iff_of_gt (hba : (a : ℝ) < b) (i j : Fin 2) {s t : ℝ} (hs : 0 ≤ s)
    (hs' : s < 2 * Real.pi) (ht : 0 ≤ t) (ht' : t < 2 * Real.pi) :
    ((hopfPairAt a b hab ha hb).proj i s = (hopfPairAt a b hab ha hb).proj j t ∧
        (hopfPairAt a b hab ha hb).height j t < (hopfPairAt a b hab ha hb).height i s) ↔
      i = 1 ∧ j = 0 ∧ s = 0 ∧ t = 0 := by
  constructor
  · rintro ⟨hp, hh⟩
    fin_cases i <;> fin_cases j
    · exact absurd hh (lt_irrefl _)
    · exact absurd hh (not_lt.2 hba.le)
    · obtain ⟨h1, h2⟩ := torusMeridian_eq_torusLongitude_iff.1 hp.symm
      exact ⟨rfl, rfl, eq_zero_of_circleExp_eq_one h2 hs hs',
        eq_zero_of_circleExp_eq_one h1 ht ht'⟩
    · exact absurd hh (lt_irrefl _)
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, hba⟩
    exact (torusMeridian_eq_torusLongitude_iff.2 ⟨Circle.exp_zero, Circle.exp_zero⟩).symm

/-- Whenever the meridian at time `s` meets the longitude at time `t`, the direction of the
meridian followed by the direction of the longitude is a positive pair for the orientation of
the torus. -/
theorem hopfPairAt_pos_at (s t : ℝ) (ht : Circle.exp t = 1) :
    ∃ (ω : TangentSpace (hopfPairAt a b hab ha hb).model
        ((hopfPairAt a b hab ha hb).proj (0 : Fin 2) s)
          [⋀^Fin (finrank ℝ (hopfPairAt a b hab ha hb).E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
      (hopfPairAt a b hab ha hb).orientation.toFun ((hopfPairAt a b hab ha hb).proj (0 : Fin 2) s)
          = rayOfNeZero ℝ ω hω ∧
        0 < ω fun k => if (k : ℕ) = 0 then (hopfPairAt a b hab ha hb).tangent (0 : Fin 2) s
          else (hopfPairAt a b hab ha hb).tangent (1 : Fin 2) t := by
  obtain ⟨ω, hω, h1, h2⟩ := torusOrientation_pos_exp s t
  rw [← mfderiv_torusMeridian_apply_one s, ← mfderiv_torusLongitude_apply_one t] at h2
  have hpt : (Circle.exp s, Circle.exp t) = torusMeridian s := by
    rw [torusMeridian, ht]
  exact (SurfaceLink.positivePair_congr_point (Q := hopfPairAt a b hab ha hb) hpt _ _).1
    ⟨ω, hω, h1, h2⟩

/-- At the crossing, the direction of the meridian followed by the direction of the longitude is
a positive pair for the orientation of the torus. -/
theorem hopfPairAt_pos :
    ∃ (ω : TangentSpace (hopfPairAt a b hab ha hb).model
        ((hopfPairAt a b hab ha hb).proj (0 : Fin 2) 0)
          [⋀^Fin (finrank ℝ (hopfPairAt a b hab ha hb).E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
      (hopfPairAt a b hab ha hb).orientation.toFun ((hopfPairAt a b hab ha hb).proj (0 : Fin 2) 0)
          = rayOfNeZero ℝ ω hω ∧
        0 < ω fun k => if (k : ℕ) = 0 then (hopfPairAt a b hab ha hb).tangent (0 : Fin 2) 0
          else (hopfPairAt a b hab ha hb).tangent (1 : Fin 2) 0 :=
  hopfPairAt_pos_at a b hab ha hb 0 0 Circle.exp_zero

/-- At the crossing, the direction of the longitude followed by the direction of the meridian is
not a positive pair for the orientation of the torus. -/
theorem hopfPairAt_not_pos_swap :
    ¬ ∃ (ω : TangentSpace (hopfPairAt a b hab ha hb).model
        ((hopfPairAt a b hab ha hb).proj (1 : Fin 2) 0)
          [⋀^Fin (finrank ℝ (hopfPairAt a b hab ha hb).E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
      (hopfPairAt a b hab ha hb).orientation.toFun ((hopfPairAt a b hab ha hb).proj (1 : Fin 2) 0)
          = rayOfNeZero ℝ ω hω ∧
        0 < ω fun k => if (k : ℕ) = 0 then (hopfPairAt a b hab ha hb).tangent (1 : Fin 2) 0
          else (hopfPairAt a b hab ha hb).tangent (0 : Fin 2) 0 := by
  have hpt : (hopfPairAt a b hab ha hb).proj (1 : Fin 2) 0 =
      (hopfPairAt a b hab ha hb).proj (0 : Fin 2) 0 :=
    (torusMeridian_eq_torusLongitude_iff.2 ⟨Circle.exp_zero, Circle.exp_zero⟩).symm
  intro h
  have h' := (SurfaceLink.positivePair_congr_point (Q := hopfPairAt a b hab ha hb) hpt _ _).1 h
  exact not_positivePair_swap (hopfPairAt a b hab ha hb).finrank_eq _ _ _
    (hopfPairAt_pos a b hab ha hb) h'

end Hopf

/-! ### Three meridians over a longitude -/

section Parallel

open scoped ContDiff

/-- The circle of the torus parallel to the meridian through the point `(1, c)`. -/
def meridianAt (c : Circle) (t : ℝ) : Circle × Circle := (Circle.exp t, c)

theorem contMDiff_meridianAt (c : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (meridianAt c) :=
  contMDiff_circleExp.prodMk contMDiff_const

theorem periodic_meridianAt (c : Circle) : Function.Periodic (meridianAt c) (2 * Real.pi) := by
  intro t
  simp [meridianAt]

theorem mfderiv_meridianAt_ne_zero (c : Circle) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (meridianAt c) t ≠ 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine mfderiv_ne_zero_of_comp (g := Prod.fst) (I' := 𝓡 1)
    ((contMDiff_fst.mdifferentiable hn) _) (((contMDiff_meridianAt c).mdifferentiable hn) t) ?_
  exact Manifold.mfderiv_circleExp_ne_zero t

theorem mfderiv_meridianAt_apply_one (c : Circle) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (meridianAt c) t (1 : ℝ) =
      (Manifold.circleExpVelocity t, 0) := by
  have h := mfderiv_prodMk_apply_one (I := 𝓡 1) (I' := 𝓡 1) (f := Circle.exp)
    (g := fun _ => c) (Manifold.mdifferentiableAt_circleExp t) mdifferentiableAt_const
  rw [mfderiv_const] at h
  exact h

end Parallel

/-- The shadows of the fan: three circles parallel to the meridian, through the points `e^{i}`,
`e^{2i}` and `e^{3i}` of the longitude, and the longitude itself as the last curve. -/
def fanShadow (i : Fin 4) : ℝ → Circle × Circle :=
  if i = Fin.last 3 then torusLongitude else meridianAt (Circle.exp ((i : ℕ) + 1 : ℝ))

/-- The levels of the fan: two thirds for the three parallel circles, one third for the
longitude. -/
def fanLevel (i : Fin 4) : unitInterval := if i = Fin.last 3 then third else twoThirds

theorem fanShadow_last : fanShadow (Fin.last 3) = torusLongitude := if_pos rfl

theorem fanShadow_castSucc (a : Fin 3) :
    fanShadow a.castSucc = meridianAt (Circle.exp ((a : ℕ) + 1 : ℝ)) :=
  if_neg (Fin.castSucc_lt_last a).ne

theorem fanLevel_last : fanLevel (Fin.last 3) = third := if_pos rfl

theorem fanLevel_castSucc (a : Fin 3) : fanLevel a.castSucc = twoThirds :=
  if_neg (Fin.castSucc_lt_last a).ne

/-- Two of the numbers `1`, `2`, `3` with the same image on the circle are equal. -/
theorem fin_eq_of_circleExp_eq {a b : Fin 3}
    (h : Circle.exp ((a : ℕ) + 1 : ℝ) = Circle.exp ((b : ℕ) + 1 : ℝ)) : a = b := by
  obtain ⟨k, hk⟩ := circleExp_inj h
  have hpi := Real.two_le_pi
  have ha : ((a : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ a.2
  have hb : ((b : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ b.2
  have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  rw [hk0] at hk
  have hab : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    simp at hk
    linarith
  exact Fin.ext (by exact_mod_cast hab)

/-- The fan: three circles parallel to the meridian at level two thirds, and the longitude at
level one third. -/
def fanLink :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 4 :=
  shadowLink fanShadow (fun i _ => fanLevel i)
    (fun i => by
      induction i using Fin.lastCases with
      | last => rw [fanShadow_last]; exact contMDiff_torusLongitude
      | cast a => rw [fanShadow_castSucc]; exact contMDiff_meridianAt _)
    (fun _ => contMDiff_const)
    (fun i => by
      induction i using Fin.lastCases with
      | last => rw [fanShadow_last]; exact periodic_torusLongitude
      | cast a => rw [fanShadow_castSucc]; exact periodic_meridianAt _)
    (fun _ _ => rfl)
    (fun i t => by
      induction i using Fin.lastCases with
      | last => rw [fanShadow_last]; exact Or.inl (mfderiv_torusLongitude_ne_zero t)
      | cast a => rw [fanShadow_castSucc]; exact Or.inl (mfderiv_meridianAt_ne_zero _ t))
    (fun i j s t h hh => by
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          rw [fanShadow_last] at h
          exact ⟨rfl, torusLongitude_inj h⟩
        | cast b =>
          rw [fanLevel_last, fanLevel_castSucc] at hh
          exact absurd hh third_ne_twoThirds
      | cast a =>
        induction j using Fin.lastCases with
        | last =>
          rw [fanLevel_last, fanLevel_castSucc] at hh
          exact absurd hh.symm third_ne_twoThirds
        | cast b =>
          rw [fanShadow_castSucc, fanShadow_castSucc] at h
          have hab : a = b := fin_eq_of_circleExp_eq (congrArg Prod.snd h)
          subst hab
          exact ⟨rfl, circleExp_inj (congrArg Prod.fst h)⟩)

theorem fanLink_mem_interior (i : Fin 4) (t : ℝ) :
    0 < ((fanLink i t).2 : ℝ) ∧ ((fanLink i t).2 : ℝ) < 1 := by
  have h : (fanLink i t).2 = fanLevel i := rfl
  rw [h]
  induction i using Fin.lastCases with
  | last => rw [fanLevel_last]; exact third_mem_Ioo
  | cast a => rw [fanLevel_castSucc]; exact twoThirds_mem_Ioo

/-- The fan in the thickened torus: three circles parallel to the meridian over the longitude. -/
def fanPair : SurfaceLink := torusPair fanLink fanLink_mem_interior

theorem fanPair_proj (i : Fin 4) (t : ℝ) : fanPair.proj i t = fanShadow i t := rfl

theorem fanPair_height (i : Fin 4) (t : ℝ) : fanPair.height i t = fanLevel i := rfl

theorem fanPair_tangent_last (t : ℝ) :
    (fanPair.tangent (Fin.last 3) t :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = (0, Manifold.circleExpVelocity t) := by
  show mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fanShadow (Fin.last 3)) t (1 : ℝ) = _
  rw [fanShadow_last]
  exact mfderiv_torusLongitude_apply_one t

theorem fanPair_tangent_castSucc (a : Fin 3) (t : ℝ) :
    (fanPair.tangent a.castSucc t :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = (Manifold.circleExpVelocity t, 0) := by
  show mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fanShadow a.castSucc) t (1 : ℝ) = _
  rw [fanShadow_castSucc]
  exact mfderiv_meridianAt_apply_one _ t

theorem fanLevel_pigeonhole (i j k : Fin 4) :
    fanLevel i = fanLevel j ∨ fanLevel j = fanLevel k ∨ fanLevel i = fanLevel k := by
  unfold fanLevel
  split_ifs <;> simp

theorem third_lt_twoThirds : ((third : unitInterval) : ℝ) < ((twoThirds : unitInterval) : ℝ) := by
  norm_num [third, twoThirds]

/-- The projection of the fan is regular: the four curves are immersed, the three parallel
circles are disjoint and each meets the longitude once, transversally. -/
theorem fanPair_isRegular : fanPair.IsRegular := by
  refine ⟨?_, ?_, ?_⟩
  · intro (i : Fin 4) t
    induction i using Fin.lastCases with
    | last =>
      rw [show fanPair.tangent (Fin.last 3) t = _ from fanPair_tangent_last t]
      exact fun h => Manifold.circleExpVelocity_ne_zero t (congrArg Prod.snd h)
    | cast a =>
      rw [show fanPair.tangent a.castSucc t = _ from fanPair_tangent_castSucc a t]
      exact fun h => Manifold.circleExpVelocity_ne_zero t (congrArg Prod.fst h)
  · intro (i : Fin 4) (j : Fin 4) (k : Fin 4) s t u _ _
    rcases fanLevel_pigeonhole i j k with h | h | h
    · exact Or.inl (congrArg (fun x : unitInterval => (x : ℝ)) h)
    · exact Or.inr (Or.inl (congrArg (fun x : unitInterval => (x : ℝ)) h))
    · exact Or.inr (Or.inr (congrArg (fun x : unitInterval => (x : ℝ)) h))
  · intro (i : Fin 4) (j : Fin 4) s t _ hh
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hh
      | cast b =>
        exact linearIndependent_pair_congr
          (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
          (fanPair_tangent_last s) (fanPair_tangent_castSucc b t)
          (linearIndependent_pair_snd (Manifold.circleExpVelocity_ne_zero s)
            (Manifold.circleExpVelocity_ne_zero t))
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        exact linearIndependent_pair_congr
          (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
          (fanPair_tangent_castSucc a s) (fanPair_tangent_last t)
          (linearIndependent_pair_fst (Manifold.circleExpVelocity_ne_zero s)
            (Manifold.circleExpVelocity_ne_zero t))
      | cast b =>
        refine absurd ?_ hh
        rw [fanPair_height, fanPair_height, fanLevel_castSucc, fanLevel_castSucc]

/-- Two parameters in `[0, 2π)` with the same image on the circle are equal. -/
theorem eq_of_circleExp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y) (hx : 0 ≤ x)
    (hx' : x < 2 * Real.pi) (hy : 0 ≤ y) (hy' : y < 2 * Real.pi) : x = y := by
  obtain ⟨k, hk⟩ := circleExp_inj h
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  rw [hk0] at hk
  simp at hk
  linarith

/-- The crossings of the fan with parameters in `[0, 2π)`: each of the three parallel circles, at
time `0`, lies over the longitude, at times `1`, `2` and `3`. -/
theorem fanPair_cross_iff (i j : Fin 4) {s t : ℝ} (hs : 0 ≤ s) (hs' : s < 2 * Real.pi)
    (ht : 0 ≤ t) (ht' : t < 2 * Real.pi) :
    (fanPair.proj i s = fanPair.proj j t ∧ fanPair.height j t < fanPair.height i s) ↔
      ∃ a : Fin 3, i = a.castSucc ∧ j = Fin.last 3 ∧ s = 0 ∧ t = (a : ℕ) + 1 := by
  have hlt := third_lt_twoThirds
  have hpi := Real.two_le_pi
  constructor
  · rintro ⟨hp, hh⟩
    rw [fanPair_height, fanPair_height] at hh
    rw [fanPair_proj, fanPair_proj] at hp
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hh (lt_irrefl _)
      | cast b =>
        rw [fanLevel_last, fanLevel_castSucc] at hh
        exact absurd hh (not_lt.2 hlt.le)
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        rw [fanShadow_castSucc, fanShadow_last] at hp
        have h1 : Circle.exp s = 1 := congrArg Prod.fst hp
        have h2 : Circle.exp ((a : ℕ) + 1 : ℝ) = Circle.exp t := congrArg Prod.snd hp
        have ha : ((a : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ a.2
        have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
        exact ⟨a, rfl, rfl, eq_zero_of_circleExp_eq_one h1 hs hs',
          (eq_of_circleExp_eq h2 (by linarith) (by linarith) ht ht').symm⟩
      | cast b =>
        rw [fanLevel_castSucc, fanLevel_castSucc] at hh
        exact absurd hh (lt_irrefl _)
  · rintro ⟨a, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [fanPair_proj, fanPair_proj, fanShadow_castSucc, fanShadow_last]
      unfold meridianAt torusLongitude
      rw [Circle.exp_zero]
    · rw [fanPair_height, fanPair_height, fanLevel_castSucc, fanLevel_last]
      exact hlt

/-- At each crossing of the fan, the direction of the upper circle followed by the direction of
the longitude is a positive pair for the orientation of the torus. -/
theorem fanPair_pos (a : Fin 3) :
    ∃ (ω : TangentSpace fanPair.model (fanPair.proj a.castSucc 0)
        [⋀^Fin (finrank ℝ fanPair.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
      fanPair.orientation.toFun (fanPair.proj a.castSucc 0) = rayOfNeZero ℝ ω hω ∧
        0 < ω fun k => if (k : ℕ) = 0 then fanPair.tangent a.castSucc 0
          else fanPair.tangent (Fin.last 3) ((a : ℕ) + 1) := by
  obtain ⟨ω, hω, h1, h2⟩ := torusOrientation_pos_exp 0 ((a : ℕ) + 1)
  rw [← fanPair_tangent_castSucc a 0, ← fanPair_tangent_last ((a : ℕ) + 1)] at h2
  have hpt : (Circle.exp 0, Circle.exp ((a : ℕ) + 1 : ℝ)) = fanPair.proj a.castSucc 0 := by
    rw [fanPair_proj, fanShadow_castSucc]
    rfl
  exact (SurfaceLink.positivePair_congr_point (Q := fanPair) hpt _ _).1 ⟨ω, hω, h1, h2⟩

end Virtual.Witnesses
