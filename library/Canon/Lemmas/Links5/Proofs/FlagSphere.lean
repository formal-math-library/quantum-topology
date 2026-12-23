/-
Closed surfaces of flags of Euler characteristic two are spheres.
-/
import Canon.Lemmas.Combinatorics.FlagSurface
import Canon.Lemmas.Links5.Proofs.FlagSpace
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Lemmas.Surface.PolygonSurface.DiscPolygon
import Canon.Lemmas.Surface.PolygonSurface.Fold

/-!
# Spheres made of flags

The space of a closed surface given by its flags is cut into one triangle for each flag. The centres
of the cells are the corners of these triangles, so the Euler number of the triangles is the Euler
characteristic of the flags, and a connected surface of Euler characteristic two is a sphere.

## Main definitions

* `Links5.trianglePresentation`: the triangles of the flags as a presentation by polygons.

## Main results

* `Links5.nonempty_homeomorph_sphere`.
-/

open Set Metric Topology

namespace Links5

/-- The point `t` of the side of the triangle from the vertex `l` to the next one. -/
noncomputable def sidePoint (l : Fin 3) (t : ℝ) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => if i = l then 1 - (projIcc 0 1 zero_le_one t : ℝ) else
      if i = l + 1 then (projIcc 0 1 zero_le_one t : ℝ) else 0, fun i => by
    have h := (projIcc (0 : ℝ) 1 zero_le_one t).2
    dsimp only
    split_ifs <;> linarith [h.1, h.2], by
    fin_cases l <;> simp [Fin.sum_univ_three]⟩

/-- The coordinates of a point of a side. -/
theorem sidePoint_apply (l : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    (sidePoint l t).1 i = if i = l then 1 - t else if i = l + 1 then t else 0 := by
  simp only [sidePoint, projIcc_of_mem _ ht]

/-- A side is a continuous arc. -/
theorem continuous_sidePoint (l : Fin 3) : Continuous (sidePoint l) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have : Continuous fun t : ℝ => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  split_ifs
  · exact continuous_const.sub this
  · exact this
  · exact continuous_const

/-- The triangle as a round disc with three sides. -/
theorem exists_triangle : ∃ h : ℂ → stdSimplex ℝ (Fin 3), ContinuousOn h (closedBall 0 1) ∧
    InjOn h (closedBall 0 1) ∧ h '' closedBall 0 1 = univ ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ j, (h z).1 j ≠ 0) ∧
        ∀ (l : Fin 3), ∀ t ∈ Icc (0 : ℝ) 1, h (Surface.rim 3 ((l : ℕ) + t)) = sidePoint l t := by
  classical
  obtain ⟨e, he⟩ := NormalSurface.exists_homeomorph_stdSimplex_closedBall
  obtain ⟨h, h₁, h₂, h₃, h₄, h₅⟩ := Surface.exists_polygon_of_arcs (D := univ)
    (B := {z : stdSimplex ℝ (Fin 3) | ∃ j, z.1 j = 0})
    ⟨(Homeomorph.Set.univ _).trans e, fun x => (he x.1).symm⟩ sidePoint
    (fun l => (continuous_sidePoint l).continuousOn)
    (fun l s hs t ht e => by
      have e := congrFun (congrArg Subtype.val e) l
      rw [sidePoint_apply _ (Ioo_subset_Icc_self hs), sidePoint_apply _ (Ioo_subset_Icc_self ht),
        if_pos rfl, if_pos rfl] at e
      linarith)
    (fun l t ht => ⟨mem_univ _, l + 2, by
      rw [sidePoint_apply _ ht]
      fin_cases l <;> simp⟩)
    (fun l => Subtype.ext (funext fun i => by
      rw [sidePoint_apply _ (right_mem_Icc.2 zero_le_one),
        sidePoint_apply _ (left_mem_Icc.2 zero_le_one)]
      fin_cases l <;> fin_cases i <;> simp))
    (fun z : stdSimplex ℝ (Fin 3) => (Finset.univ.filter fun j => z.1 j = 0))
    (fun l => {l + 1, l + 2}) (fun l => {l + 2})
    (fun l => by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        sidePoint_apply _ (left_mem_Icc.2 zero_le_one)]
      fin_cases l <;> fin_cases i <;> simp)
    (fun l t ht => by
      have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
      have h2 : t ≠ 0 := ht.1.ne'
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        sidePoint_apply _ (Ioo_subset_Icc_self ht)]
      fin_cases l <;> fin_cases i <;> simp [h1, h2]) (by decide)
  exact ⟨h, h₁, h₂, h₃, fun z hz j hj => h₄ z hz ⟨j, hj⟩, h₅⟩

variable {Φ : Type} {s : Fin 3 → Equiv.Perm Φ}

/-- The space of a closed flag surface cut into the triangles of its flags. -/
noncomputable def trianglePresentation (hs : ∀ i x, s i (s i x) = x) (hne : ∀ i x, s i x ≠ x) :
    Surface.PolygonPresentation (FlagSpace s) Φ where
  sides _ := 3
  two_le _ := by norm_num
  map x z := .point s x (exists_triangle.choose z)
  continuousOn x := (FlagSpace.continuous_point x).comp_continuousOn exists_triangle.choose_spec.1
  partner a := ⟨s (a.2 + 2) a.1, a.2⟩
  partner_partner a := by simp [hs]
  partner_ne a e := hne _ _ (congrArg Sigma.fst e)
  flipped _ := false
  glue a t ht := by
    have h := exists_triangle.choose_spec.2.2.2.2
    simp only [Surface.turnParam]
    rw [if_neg (by simp), h _ t ht]
    refine (FlagSpace.point_step ?_ _).symm
    rw [sidePoint_apply _ ht]
    generalize a.2 = l
    fin_cases l <;> simp
  cover p := by
    obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
    obtain ⟨w, hw, rfl⟩ := exists_triangle.choose_spec.2.2.1.ge (mem_univ z)
    exact ⟨x, w, hw, rfl⟩
  interior_inj x z hz y w hw e := by
    obtain ⟨-, hi, -, hb, -⟩ := exists_triangle.choose_spec
    obtain ⟨e, h⟩ := FlagSpace.point_eq_point_iff.1 e
    have hzw := hi hw (ball_subset_closedBall hz) e
    subst hzw
    exact ⟨h.eq_of_forall_ne (hb _ hz), rfl⟩
  side_inj a t ht y w hw e := by
    obtain ⟨-, hi, -, -, hb⟩ := exists_triangle.choose_spec
    obtain ⟨e, h⟩ := FlagSpace.point_eq_point_iff.1 e
    have hzw := hi hw (Surface.rim_mem_closedBall _ _) e
    subst hzw
    rw [hb _ t (Ioo_subset_Icc_self ht)] at h
    refine (h.symm.eq_or_eq_of_forall_ne (i := a.2 + 2) (hs _) fun j hj => ?_).imp
      (fun h => ⟨h, rfl⟩) fun h => ⟨h, by simp [Surface.turnParam]⟩
    rw [sidePoint_apply _ (Ioo_subset_Icc_self ht)]
    have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h2 : t ≠ 0 := ht.1.ne'
    revert hj
    generalize a.2 = l
    fin_cases l <;> fin_cases j <;> simp [h1, h2]

open FlagSurface StateCircles

/-- Flags share a cell of dimension `l` when they are joined by changes of the other cells. -/
theorem sharesCells_vertex_iff {r₀ r₁ r₂ : Equiv.Perm Φ} (l : Fin 3) (x y : Φ) :
    SharesCells ![r₀, r₁, r₂] (sidePoint l 0).1 x y ↔
      (![circleSetoid r₁ r₂, circleSetoid r₀ r₂, circleSetoid r₀ r₁] l) x y := by
  have hv : ∀ i, (sidePoint l 0).1 i = 0 ↔ i ≠ l := fun i => by
    rw [sidePoint_apply _ (left_mem_Icc.2 zero_le_one)]
    by_cases h : i = l <;> simp [h]
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨i, hi, rfl⟩ := h
      rw [hv] at hi
      fin_cases l <;> fin_cases i
      · exact absurd rfl hi
      · exact circleSetoid_left r₁ r₂ x
      · exact circleSetoid_right r₁ r₂ x
      · exact circleSetoid_left r₀ r₂ x
      · exact absurd rfl hi
      · exact circleSetoid_right r₀ r₂ x
      · exact circleSetoid_left r₀ r₁ x
      · exact circleSetoid_right r₀ r₁ x
      · exact absurd rfl hi
    | refl x => exact Setoid.refl' _ x
    | symm x y _ ih => exact Setoid.symm' _ ih
    | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'
  · let S : Setoid Φ := ⟨SharesCells ![r₀, r₁, r₂] (sidePoint l 0).1, .refl, .symm, .trans⟩
    have hS : ∀ i, i ≠ l → ∀ x, S x (![r₀, r₁, r₂] i x) := fun i hi x => .step ((hv i).2 hi) x
    fin_cases l
    · exact fun h => circleSetoid_le (r := S) (hS 1 (by decide)) (hS 2 (by decide)) h
    · exact fun h => circleSetoid_le (r := S) (hS 0 (by decide)) (hS 2 (by decide)) h
    · exact fun h => circleSetoid_le (r := S) (hS 0 (by decide)) (hS 1 (by decide)) h

variable {r₀ r₁ r₂ : Equiv.Perm Φ} (h : IsFlagSurface r₀ r₁ r₂)

/-- The triangles of the flags of a closed surface. -/
noncomputable def surfacePresentation : Surface.PolygonPresentation (FlagSpace ![r₀, r₁, r₂]) Φ :=
  trianglePresentation (by
    intro i
    fin_cases i
    exacts [h.invol₀, h.invol₁, h.invol₂]) (by
    intro i
    fin_cases i
    exacts [h.ne₀, h.ne₁, h.ne₂])

/-- The Euler number of the triangles is the Euler characteristic of the flags. -/
theorem eulerNumber_surfacePresentation [Fintype Φ] :
    (surfacePresentation h).eulerNumber = eulerChar r₀ r₁ r₂ := by
  have hV : (surfacePresentation h).vertexSet.ncard =
      numCircles r₁ r₂ + numCircles r₀ r₂ + numCircles r₀ r₁ := by
    let S : Fin 3 → Setoid Φ := ![circleSetoid r₁ r₂, circleSetoid r₀ r₂, circleSetoid r₀ r₁]
    let f : (Σ l, Quotient (S l)) → FlagSpace ![r₀, r₁, r₂] := fun a =>
      Quotient.lift (fun x => FlagSpace.point ![r₀, r₁, r₂] x (sidePoint a.1 0)) (fun x y hxy =>
        FlagSpace.point_eq_point_iff.2 ⟨rfl, (sharesCells_vertex_iff a.1 x y).2 hxy⟩) a.2
    have hf : Function.Injective f := by
      rintro ⟨l, a⟩ ⟨m, b⟩ e
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      obtain ⟨e, hxy⟩ := FlagSpace.point_eq_point_iff.1 e
      obtain rfl : l = m := by
        have e := congrFun (congrArg Subtype.val e) l
        rw [sidePoint_apply _ (left_mem_Icc.2 zero_le_one),
          sidePoint_apply _ (left_mem_Icc.2 zero_le_one)] at e
        by_contra hne
        simp [hne] at e
      exact congrArg (Sigma.mk l) (Quotient.sound ((sharesCells_vertex_iff l x y).1 hxy))
    have hr : range f = (surfacePresentation h).vertexSet := by
      obtain ⟨-, -, -, -, hb⟩ := exists_triangle.choose_spec
      have hp : ∀ a : (surfacePresentation h).Side, (surfacePresentation h).point a 0 =
          FlagSpace.point ![r₀, r₁, r₂] a.1 (sidePoint a.2 0) := fun a =>
        congrArg (FlagSpace.point _ a.1) (hb a.2 0 (left_mem_Icc.2 zero_le_one))
      ext p
      constructor
      · rintro ⟨⟨l, a⟩, rfl⟩
        obtain ⟨x, rfl⟩ := Quotient.exists_rep a
        exact ⟨⟨x, l⟩, hp ⟨x, l⟩⟩
      · rintro ⟨a, rfl⟩
        exact ⟨⟨a.2, Quotient.mk _ a.1⟩, (hp a).symm⟩
    rw [← hr, ncard_range_of_injective hf, Nat.card_sigma, Fin.sum_univ_three]
    rfl
  have h4 := h.card_eq_four_mul
  rw [Nat.card_eq_fintype_card] at h4
  rw [Surface.PolygonPresentation.eulerNumber, hV, eulerChar]
  have hs : ∑ i, (surfacePresentation h).sides i = Fintype.card Φ * 3 := by
    rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    rfl
  rw [hs]
  push_cast
  omega

/-- The triangles of a connected surface are connected. -/
theorem isConnected_surfacePresentation [Nonempty Φ] (hc : IsConnected r₀ r₁ r₂) :
    (surfacePresentation h).IsConnected := by
  refine ⟨inferInstance, fun x y => ?_⟩
  let S : Setoid Φ := ⟨Relation.ReflTransGen (surfacePresentation h).Adjacent, fun _ => .refl,
    fun e => by
      induction e with
      | refl => exact .refl
      | tail _ h ih => exact .head h.symm ih, fun e e' => e.trans e'⟩
  have hS : ∀ i x, S x (![r₀, r₁, r₂] i x) := fun i x =>
    .single ⟨⟨x, (i + 1 : Fin 3)⟩, rfl, by
      show ![r₀, r₁, r₂] (i + 1 + 2) x = _
      fin_cases i <;> rfl⟩
  exact flagSetoid_le (r := S) (hS 0) (hS 1) (hS 2) (hc x y)

include h in
/-- **A closed flag surface of Euler characteristic two is a sphere.** -/
theorem nonempty_homeomorph_sphere [Finite Φ] [Nonempty Φ] (hc : IsConnected r₀ r₁ r₂)
    (hχ : eulerChar r₀ r₁ r₂ = 2) :
    Nonempty (FlagSpace ![r₀, r₁, r₂] ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  cases nonempty_fintype Φ
  exact (surfacePresentation h).nonempty_homeomorph_sphere_of_eulerNumber_eq_two
    (isConnected_surfacePresentation h hc) ((eulerNumber_surfacePresentation h).trans hχ)

end Links5
