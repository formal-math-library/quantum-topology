/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.NormalSurfaces.Haken.Bridge.EndFlags
import Canon.Topology.PathTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The developing function of a surface made of polygons

Transports of paths in a glued space and in a surface in it are given, with places of the points
of the tetrahedra.  When the cochains on the ends of the polygons have potentials on the lifted
corners, a function of the points of the surface and the elements of the first group follows
every path inside a polygon: it is carried by the transport in the space and moves by the
transport in the surface.

* `NormalSurfaces.Haken.discMap`: the map of a polygon.
* `NormalSurfaces.Haken.exists_polygonPotential`: the function.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric NormalSurface TetrahedralGluing Surface
open scoped unitInterval

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {ι : Type}
  {P : PolygonPresentation S ι} {tet : ι → τ} {D : ι → Set (stdSimplex ℝ (Fin 4))}
  {φ : ι → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}

/-- The map of a polygon on the closed disc. -/
noncomputable def discMap (P : PolygonPresentation S ι) (i : ι) :
    C(closedBall (0 : ℂ) 1, S) :=
  ⟨fun w => P.map i w, (P.continuousOn i).domRestrict⟩

/-- The closed disc is contractible. -/
theorem contractibleSpace_disc : ContractibleSpace (closedBall (0 : ℂ) 1) :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

/-- The point at the parameter `u` of a side, in the disc. -/
noncomputable def sideSpot (s : P.Side) (u : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨rim (P.sides s.1) (s.2 + u), rim_mem_closedBall _ _⟩

/-- The part of a side from an end to the parameter `t`. -/
noncomputable def sidePart (s : P.Side) (b : Bool) (t : ℝ) :
    Path (sideSpot s (turnParam b 0)) (sideSpot s (turnParam b t)) where
  toFun r := sideSpot s (turnParam b (r * t))
  continuous_toFun := ((continuous_rim _).comp (continuous_const.add (by
    unfold turnParam
    cases b <;> simp <;> fun_prop))).subtype_mk _
  source' := by simp
  target' := by simp

/-- Any two functions of the ends of one polygon unchanged at the corners and along the sides
agree. -/
theorem eq_of_forall_step [Fintype ι] {X : Type*} {K : P.Side × Bool → X}
    (hswap : ∀ e, K (cornerSwap P e) = K e) (hside : ∀ e : P.Side × Bool, K (e.1, !e.2) = K e)
    (i : ι) (l : Fin (P.sides i)) (b : Bool) (h0 : 0 < P.sides i) :
    K (⟨i, l⟩, b) = K (⟨i, ⟨0, h0⟩⟩, false) := by
  obtain ⟨n, hn⟩ := l
  induction n generalizing b with
  | zero =>
    cases b
    · rfl
    · exact hside (⟨i, ⟨0, hn⟩⟩, false)
  | succ n ih =>
    have hn' : n < P.sides i := Nat.lt_of_succ_lt hn
    have hnext : P.next ⟨i, ⟨n, hn'⟩⟩ = ⟨i, ⟨n + 1, hn⟩⟩ := by
      simp only [PolygonPresentation.next, Nat.mod_eq_of_lt hn]
    have h1 : K (⟨i, ⟨n + 1, hn⟩⟩, false) = K (⟨i, ⟨n, hn'⟩⟩, true) := by
      have := hswap (⟨i, ⟨n, hn'⟩⟩, true)
      simp only [cornerSwap, if_true, hnext] at this
      exact this
    cases b
    · exact h1.trans (ih true hn')
    · exact ((hside (⟨i, ⟨n + 1, hn⟩⟩, false)).trans h1).trans (ih true hn')

/-- A point of a polygon is inside, inside a side or a corner. -/
theorem disc_cases (i : ι) (w : closedBall (0 : ℂ) 1) :
    (w : ℂ) ∈ ball (0 : ℂ) 1 ∨
      (∃ (s : P.Side) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 ∧ s.1 = i ∧
        (w : ℂ) = rim (P.sides s.1) (s.2 + u)) ∨
      ∃ e : P.Side × Bool, e.1.1 = i ∧ (w : ℂ) = endCentre P e := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 w.2) with h | h
  · exact Or.inl (mem_ball_zero_iff.2 h)
  obtain ⟨T', hT', hw⟩ := exists_rim_eq (sides_ne_zero P i) h
  obtain ⟨l, v, hv, rfl⟩ : ∃ (l : Fin (P.sides i)) (v : ℝ), v ∈ Ico (0 : ℝ) 1 ∧
      (l : ℝ) + v = T' :=
    ⟨⟨⌊T'⌋₊, (Nat.floor_lt hT'.1).2 hT'.2⟩, T' - ⌊T'⌋₊,
      ⟨by linarith [Nat.floor_le hT'.1], by linarith [Nat.lt_floor_add_one T']⟩, by simp⟩
  rcases eq_or_lt_of_le hv.1 with h0 | h0
  · exact Or.inr (Or.inr ⟨(⟨i, l⟩, false), rfl, by simp [endCentre, turnParam, ← hw, ← h0]⟩)
  · exact Or.inr (Or.inl ⟨⟨i, l⟩, v, ⟨h0, hv.2⟩, rfl, hw.symm⟩)

/-- A function on the polygons that agrees along the glued sides and at the corners is a
function of the surface. -/
theorem exists_descent [Fintype ι] {β : Type*} (hJ : JoinedCorners P univ)
    (f : ι → closedBall (0 : ℂ) 1 → β)
    (hside : ∀ (s : P.Side) (b : Bool), ∀ t ∈ Icc (0 : ℝ) 1,
      f (P.partner s).1 (sideSpot (P.partner s) (turnParam (xor b (P.flipped s)) t)) =
        f s.1 (sideSpot s (turnParam b t)))
    (hswap : ∀ e, f (cornerSwap P e).1.1
        (sideSpot (cornerSwap P e).1 (turnParam (cornerSwap P e).2 0)) =
      f e.1.1 (sideSpot e.1 (turnParam e.2 0))) :
    ∃ F : S → β, ∀ i w, F (discMap P i w) = f i w := by
  classical
  let c : P.Side × Bool → closedBall (0 : ℂ) 1 := fun e => sideSpot e.1 (turnParam e.2 0)
  have hcorner : ∀ e e' : P.Side × Bool, endPoint P e 0 = endPoint P e' 0 →
      f e'.1.1 (c e') = f e.1.1 (c e) := by
    intro e e' he
    have hchain := hJ e e' (mem_univ _) (mem_univ _) he
    clear he
    induction hchain with
    | refl => rfl
    | @tail a b _ hst ih =>
      refine Eq.trans ?_ ih
      rcases hst with rfl | rfl
      · exact hswap a
      · obtain ⟨s, b⟩ := a
        rw [glueEnd_of_mem (mem_univ _)]
        exact hside s b 0 (left_mem_Icc.2 zero_le_one)
  have hinj : ∀ (i j : ι) (w z : closedBall (0 : ℂ) 1),
      ((w : ℂ) ∈ ball (0 : ℂ) 1 ∨ ∃ (s : P.Side) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 ∧ s.1 = i ∧
        (w : ℂ) = rim (P.sides s.1) (s.2 + u)) →
      P.map i w = P.map j z → f j z = f i w := by
    rintro i j w z (hw | ⟨s, u, hu, rfl, hw⟩) he
    · obtain ⟨rfl, hzw⟩ := P.interior_inj i w hw j z z.2 he.symm
      rw [Subtype.ext hzw]
    · obtain rfl : w = sideSpot s u := Subtype.ext hw
      rcases P.side_inj s u hu j z z.2 he.symm with ⟨rfl, hz⟩ | ⟨rfl, hz⟩
      · rw [show z = sideSpot s u from Subtype.ext hz]
      · rw [show z = sideSpot (P.partner s) (turnParam (P.flipped s) u) from Subtype.ext hz]
        simpa [turnParam] using hside s false u (Ioo_subset_Icc_self hu)
  have hwd : ∀ (i j : ι) (w z : closedBall (0 : ℂ) 1), P.map i w = P.map j z →
      f j z = f i w := by
    intro i j w z he
    rcases disc_cases (P := P) i w with hw | hw | ⟨e, rfl, hw⟩
    · exact hinj i j w z (Or.inl hw) he
    · exact hinj i j w z (Or.inr hw) he
    rcases disc_cases (P := P) j z with hz | hz | ⟨e', rfl, hz⟩
    · exact (hinj j _ z w (Or.inl hz) he.symm).symm
    · exact (hinj j _ z w (Or.inr hz) he.symm).symm
    obtain rfl : w = c e := Subtype.ext hw
    obtain rfl : z = c e' := Subtype.ext hz
    exact hcorner e e' he
  choose J W hW hJW using P.cover
  exact ⟨fun y => f (J y) ⟨W y, hW y⟩, fun i w =>
    hwd i _ w ⟨W _, hW _⟩ (hJW (discMap P i w)).symm⟩

variable [Fintype ι] {G H : Type*} [Group G] [Group H]

omit [Fintype ι] in
/-- The transport from the centre of a polygon. -/
theorem exists_discTransport (TH : PathTransport S H) :
    ∃ A : ι → closedBall (0 : ℂ) 1 → H, ∀ i {w z : closedBall (0 : ℂ) 1} (δ : Path w z),
      A i w * TH.toFun (δ.map (discMap P i).continuous) = A i z := by
  have := contractibleSpace_disc
  refine ⟨fun i w => TH.toFun ((PathConnectedSpace.somePath
    (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1) w).map
      (discMap P i).continuous), fun i w z δ => ?_⟩
  rw [← TH.map_trans, ← Path.map_trans]
  exact TH.map_homotopic
    ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, (discMap P i).continuous⟩)

omit [Fintype ι] in
/-- The transport along a part of a side is that along the glued part. -/
theorem toFun_sidePart_partner (TH : PathTransport S H) (s : P.Side) (b : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    TH.toFun ((sidePart (P.partner s) (xor b (P.flipped s)) t).map
        (discMap P (P.partner s).1).continuous) =
      TH.toFun ((sidePart s b t).map (discMap P s.1).continuous) := by
  refine TH.toFun_congr _ _ fun r => ?_
  have hrt : (r : ℝ) * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg r.2.1 ht.1, mul_le_one₀ r.2.2 ht.1 ht.2⟩
  show P.map _ (rim _ (_ + turnParam (xor b (P.flipped s)) (r * t))) =
    P.map _ (rim _ (_ + turnParam b (r * t)))
  rw [P.glue s _ (turnParam_mem_Icc.2 hrt), turnParam_turnParam, Bool.xor_comm]

/-- Two potentials of the ends with one change along every side differ by one value on each
polygon. -/
theorem exists_polygonShift {X : Type*} {F : P.Side × Bool → H} {Q : P.Side × Bool → X → H}
    (hF : ∀ e, F (cornerSwap P e) = F e) (hQ₁ : ∀ e h, Q (cornerSwap P e) h = Q e h)
    (hQ : ∀ e h, (Q e h)⁻¹ * Q (e.1, !e.2) h = (F e)⁻¹ * F (e.1, !e.2)) :
    ∃ K : ι → X → H, ∀ (e : P.Side × Bool) h, K e.1.1 h * F e = Q e h := by
  have hne : ∀ i, 0 < P.sides i := fun i => by have := P.two_le i; omega
  refine ⟨fun i h => Q (⟨i, ⟨0, hne i⟩⟩, false) h * (F (⟨i, ⟨0, hne i⟩⟩, false))⁻¹,
    fun e h => ?_⟩
  have hconst := eq_of_forall_step (P := P) (K := fun e => Q e h * (F e)⁻¹)
    (fun e => by simp only [hQ₁, hF]) (fun e => by
      have h1 : Q (e.1, !e.2) h = Q e h * ((F e)⁻¹ * F (e.1, !e.2)) := by
        rw [← hQ e h, mul_inv_cancel_left]
      show Q (e.1, !e.2) h * (F (e.1, !e.2))⁻¹ = Q e h * (F e)⁻¹
      rw [h1]
      group) e.1.1 e.1.2 e.2 (hne _)
  exact (congrArg (· * F e) hconst.symm).trans (inv_mul_cancel_right _ _)

/-- **The developing function**: it follows the paths inside the polygons. -/
theorem exists_polygonPotential (hlift : PresentationLift P tet D φ face)
    (hJ : JoinedCorners P univ) (T : PathTransport g.space G) (TH : PathTransport S H)
    (place : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → G) (κ : τ × Fin 4 → G)
    (hplace : ∀ (t : τ) {z z' : stdSimplex ℝ (Fin 4)} (δ : Path z z'),
      place ⟨t, z⟩ * T.toFun (δ.map (f := fun p => Quot.mk g.Glued ⟨t, p⟩)
        (continuous_quot_mk.comp continuous_sigmaMk)) = place ⟨t, z'⟩)
    (hκ : ∀ (f : τ × Fin 4) (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) f.2 = 0 →
      place ⟨f.1, z⟩ * (place ⟨(g.partner f).1, relabelPoint (g.vertexMap f)⁻¹ z⟩)⁻¹ = κ f)
    (hdev : ∀ F : P.Side × Bool → H, (∀ e, F (cornerSwap P e) = F e) →
      (∀ e : P.Side × Bool, (F (glueEnd P univ e))⁻¹ *
        F ((glueEnd P univ e).1, !(glueEnd P univ e).2) = (F e)⁻¹ * F (e.1, !e.2)) →
      ∃ Q : P.Side × Bool → G → H, (∀ e h, Q (cornerSwap P e) h = Q e h) ∧
        (∀ e h, Q (glueEnd P univ e) (h * κ (tet e.1.1, face e.1)) = Q e h) ∧
        ∀ e h, (Q e h)⁻¹ * Q (e.1, !e.2) h = (F e)⁻¹ * F (e.1, !e.2)) :
    ∃ Λ : S → G → H, ∀ i (w z : closedBall (0 : ℂ) 1) (δ : Path w z) (k : G),
      Λ (discMap P i z) (k * T.toFun ((δ.map (discMap P i).continuous).map
        continuous_subtype_val)) =
        Λ (discMap P i w) k * TH.toFun (δ.map (discMap P i).continuous) := by
  classical
  obtain ⟨A, hA⟩ := exists_discTransport (P := P) TH
  let c : P.Side × Bool → closedBall (0 : ℂ) 1 := fun e => sideSpot e.1 (turnParam e.2 0)
  let F : P.Side × Bool → H := fun e => A e.1.1 (c e)
  have hcc : ∀ e : P.Side × Bool, (c e : ℂ) = endCentre P e := fun e => rfl
  have hother : ∀ (s : P.Side) (b : Bool), sideSpot s (turnParam b 1) = c (s, !b) := fun s b => by
    cases b <;> simp [c, turnParam]
  have hFside : ∀ (s : P.Side) (b : Bool), F (s, b) *
      TH.toFun ((sidePart s b 1).map (discMap P s.1).continuous) = F (s, !b) := fun s b => by
    show A s.1 (sideSpot s (turnParam b 0)) * _ = A s.1 (c (s, !b))
    rw [hA, hother]
  have hFswap : ∀ e, F (cornerSwap P e) = F e := fun e => by
    have key : ∀ (i j : ι) (w z : closedBall (0 : ℂ) 1), i = j → (w : ℂ) = z → A i w = A j z := by
      rintro i _ w z rfl h
      rw [Subtype.ext h]
    exact key _ _ _ _ (fst_cornerSwap e) (endCentre_cornerSwap e)
  have hFedge : ∀ e : P.Side × Bool, (F (glueEnd P univ e))⁻¹ *
      F ((glueEnd P univ e).1, !(glueEnd P univ e).2) = (F e)⁻¹ * F (e.1, !e.2) := by
    rintro ⟨s, b⟩
    rw [glueEnd_of_mem (mem_univ _)]
    simp only
    rw [← hFside (P.partner s) (xor b (P.flipped s)), ← hFside s b,
      toFun_sidePart_partner TH s b (right_mem_Icc.2 zero_le_one), inv_mul_cancel_left,
      inv_mul_cancel_left]
  obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := hdev F hFswap hFedge
  obtain ⟨K, hK⟩ := exists_polygonShift hFswap hQ₁ hQ
  let Λ₀ : ι → closedBall (0 : ℂ) 1 → G → H := fun i w k =>
    K i (k * (place ⟨tet i, φ i w⟩)⁻¹) * A i w
  have hstep : ∀ i {w z : closedBall (0 : ℂ) 1} (δ : Path w z) k,
      Λ₀ i z (k * T.toFun ((δ.map (discMap P i).continuous).map continuous_subtype_val)) =
        Λ₀ i w k * TH.toFun (δ.map (discMap P i).continuous) := by
    intro i w z δ k
    have hp := hplace (tet i) (δ.map (hlift.continuousOn i).domRestrict)
    have hT : T.toFun ((δ.map (discMap P i).continuous).map continuous_subtype_val) =
        T.toFun ((δ.map (hlift.continuousOn i).domRestrict).map
          (f := fun p => Quot.mk g.Glued ⟨tet i, p⟩)
          (continuous_quot_mk.comp continuous_sigmaMk)) :=
      T.toFun_congr _ _ fun r => hlift.map_eq i _ (δ r).2
    simp only [Set.domRestrict_apply] at hp
    simp only [Λ₀, ← hA i δ, hT, ← mul_assoc, ← hp]
    simp [mul_assoc]
  -- the values on the two sides of a glued side
  have hQside : ∀ (s : P.Side) (b : Bool) (k : G), ∀ t ∈ Icc (0 : ℝ) 1,
      Λ₀ (P.partner s).1 (sideSpot (P.partner s) (turnParam (xor b (P.flipped s)) t)) k =
        Λ₀ s.1 (sideSpot s (turnParam b t)) k := by
    intro s b k t ht
    have hmate := hlift.partner_point s _ (turnParam_mem_Icc (b := b).2 ht)
    rw [turnParam_turnParam, Bool.xor_comm] at hmate
    have hκ' := hκ (tet s.1, face s) _ (lift_mem_faceSet hlift s (turnParam_mem_Icc (b := b).2 ht))
    rw [← hmate, ← hlift.partner_face s] at hκ'
    show K _ _ * A _ _ = K _ _ * A _ _
    rw [← hA _ (sidePart (P.partner s) (xor b (P.flipped s)) t), ← hA _ (sidePart s b t),
      toFun_sidePart_partner TH s b ht, ← mul_assoc, ← mul_assoc]
    congr 1
    show K _ _ * F (P.partner s, xor b (P.flipped s)) = K _ _ * F (s, b)
    rw [hK (P.partner s, xor b (P.flipped s)), hK (s, b)]
    conv_rhs => rw [← hQ₂]
    rw [glueEnd_of_mem (mem_univ _), ← hκ']
    congr 1
    simp only [sideSpot]
    group
  have hswap : ∀ e, Λ₀ (cornerSwap P e).1.1 (c (cornerSwap P e)) = Λ₀ e.1.1 (c e) := by
    intro e
    funext k
    show K _ _ * F (cornerSwap P e) = K _ _ * F e
    rw [hK, hK, hQ₁]
    simp only [hcc, fst_cornerSwap, endCentre_cornerSwap]
  obtain ⟨Λ, hΛ⟩ := exists_descent hJ Λ₀ (fun s b t ht => funext fun k => hQside s b k t ht) hswap
  exact ⟨Λ, fun i w z δ k => by rw [hΛ, hΛ, hstep]⟩

end NormalSurfaces.Haken
