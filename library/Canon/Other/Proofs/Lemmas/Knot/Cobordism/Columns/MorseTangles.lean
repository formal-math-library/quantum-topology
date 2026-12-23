import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedPoints
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CrossinglessDisc
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseKind
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseSheet
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap

/-!
# Tangles over the discs of Morse events

A small column about a non-degenerate critical point, alone over its place and without vertical
tangent vector, has crossingless tangles over its disc. At an extremum they have no ends and one
circle in all; at a saddle they have four ends, joined in the two ways, and no circle.

## Main results

* `LinkCobordism.exists_morseColumn_tangles`;
* `LinkCobordism.IsFine.exists_morseTangleColumn`.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

open UnorientedVirtualTangleDiagram

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime} {D : T.MorseData p}
  {coord : SpaceTime → ℝ × ℝ} {δ r a b τ : ℝ} {L : Link} {m : ℕ} {e : Fin m → PictureEnd}
  {U : VirtualTangleDiagram m} {point : Fin U.numCrossings → ℝ × ℝ}
  {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A point of the plane is on a circle if it is on the closed disc and not on the open one. -/
private theorem distSq_eq_iff {x : ℝ × ℝ} {q : SpaceTime} :
    distSq x q.1 = r ^ 2 ↔ shadowPoint q ∈ roundDisc x r ∧ shadowPoint q ∉ openRoundDisc x r :=
  ⟨fun h => ⟨h.le, h.ge.not_gt⟩, fun h => le_antisymm h.1 (not_lt.1 h.2)⟩

/-- A rim point of a column flows along the surface to rim points at all its times. -/
private theorem rim_flow {x c₀ : ℝ × ℝ} {ρ : ℝ} (M : T.ColumnMotion x r c₀ ρ a b) {q : SpaceTime}
    (hq : q ∈ T.carrier) (ht : q.2 ∈ Icc a b) (hd : distSq x q.1 = r ^ 2) {s : ℝ}
    (hs : s ∈ Icc a b) :
    M.flow (s - q.2) q ∈ T.carrier ∧ (M.flow (s - q.2) q).2 = s ∧
      distSq x (M.flow (s - q.2) q).1 = r ^ 2 := by
  rw [distSq_eq_iff] at hd
  obtain ⟨h, h', -⟩ := M.orbit_mem hq ht (.inl hd.2) hs
  refine ⟨h, h', distSq_eq_iff.2 ?_⟩
  rw [M.shadowPoint_flow, M.mem_roundDisc_iff, M.mem_openRoundDisc_iff]
  exact hd

variable (hS : D.IsSheetOver coord δ) (hr : r < δ) (hr0 : 0 < r) (hab : b - a < δ)
  (hp : p.2 ∈ Ioo a b)

include hr hr0 hab hp in
private theorem piece_subset : T.columnPiece (shadowPoint p) r a b ⊆
    T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ) := fun q hq =>
  ⟨hq.1, (show (q.1 0 - (shadowPoint p).1) ^ 2 + (q.1 1 - (shadowPoint p).2) ^ 2 ≤ r ^ 2
      from hq.2.1).trans (pow_le_pow_left₀ hr0.le hr.le 2),
    by constructor <;> linarith [hq.2.2.1, hq.2.2.2, hp.1, hp.2]⟩

include hS hr hr0 hab hp in
private theorem isEmpty_crossings (hτ : τ ∈ Icc a b) (hL : T.IsSliceAt τ L)
    (hU : L.IsFilling (.disc (shadowPoint p) r) e U point ends circle) :
    IsEmpty (Fin U.numCrossings) :=
  hU.isEmpty_crossings fun i s j u hd he => by
    have hmem : ∀ i s, L.shadow i s ∈ roundDisc (shadowPoint p) r →
        ((L.curve i s, τ) : SpaceTime) ∈ T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ) :=
      fun i s hd => piece_subset hr hr0 hab hp
        ⟨hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩), hd, hτ⟩
    exact congrArg Prod.fst (hS.injOn (hmem i s hd) (hmem j u (he ▸ hd)) he)

include hS in
/-- The point with coordinates zero is the critical one. -/
private theorem eq_of_coord_eq_zero {q : SpaceTime}
    (hq : q ∈ T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ)) (h : coord q = 0) : q = p := by
  rw [← hS.point_coord q hq, h, D.point_zero]

include hr0 in
/-- The critical point is not on the rim. -/
private theorem distSq_ne {q : SpaceTime} (h : q = p) : distSq (shadowPoint p) q.1 ≠ r ^ 2 := by
  subst h
  simpa [distSq, shadowPoint] using (pow_pos hr0 2).ne

include hS hr hr0 hab hp in
/-- At an extremum nothing is over the rim. -/
private theorem no_rim (hρ : D.ρ = D.σ) {c₀ : ℝ × ℝ} {R : ℝ}
    (M : T.ColumnMotion (shadowPoint p) r c₀ R a b) {q : SpaceTime} (hq : q ∈ T.carrier)
    (ht : q.2 ∈ Icc a b) : distSq (shadowPoint p) q.1 ≠ r ^ 2 := fun hd => by
  obtain ⟨h₁, h₂, h₃⟩ := rim_flow M hq ht hd (s := p.2) (Ioo_subset_Icc_self hp)
  have hmem := piece_subset hr hr0 hab hp
    ⟨h₁, h₃.le, h₂.symm ▸ Ioo_subset_Icc_self hp⟩
  refine distSq_ne hr0 (eq_of_coord_eq_zero hS hmem ?_) h₃
  have ht' : (D.point (coord (M.flow (p.2 - q.2) q))).2 = p.2 := by
    rw [hS.point_coord _ hmem, h₂]
  simp only [MorseData.point, hρ] at ht'
  rcases D.sign_σ with e | e <;> rw [e] at ht' <;>
    exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg (coord (M.flow (p.2 - q.2) q)).1,
        sq_nonneg (coord (M.flow (p.2 - q.2) q)).2]))
      (pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg (coord (M.flow (p.2 - q.2) q)).1,
        sq_nonneg (coord (M.flow (p.2 - q.2) q)).2]))

include hS hr hr0 hab hp in
/-- On the side that an extremum does not reach there is no circle. -/
private theorem numFreeCircles_of_neg (hρ : D.ρ = D.σ) (hτ : τ ∈ Icc a b)
    (hside : D.σ * (τ - p.2) < 0) (hL : T.IsSliceAt τ L)
    (hU : L.IsFilling (.disc (shadowPoint p) r) e U point ends circle) :
    U.numFreeCircles = 0 := by
  refine hU.numFreeCircles_eq_zero (f := fun _ => 0) continuousOn_const fun S hS' _ x hx => ?_
  obtain ⟨hxL, hxd⟩ := hS' hx
  have hmem := piece_subset (T := T) hr hr0 hab hp
    (show ((x, τ) : SpaceTime) ∈ T.columnPiece (shadowPoint p) r a b from
      ⟨hL.1.symm.subset hxL, hxd, hτ⟩)
  have ht : (D.point (coord (x, τ))).2 = τ := congrArg Prod.snd (hS.point_coord _ hmem)
  simp only [MorseData.point, hρ] at ht
  exfalso
  rcases D.sign_σ with e | e <;> rw [e] at ht hside <;>
    nlinarith [sq_nonneg (coord (x, τ)).1, sq_nonneg (coord (x, τ)).2]

include hS hr hr0 hab hp in
/-- On the side that an extremum reaches there is one circle. -/
private theorem numFreeCircles_of_pos (hρ : D.ρ = D.σ) {c₀ : ℝ × ℝ} {R : ℝ}
    (M : T.ColumnMotion (shadowPoint p) r c₀ R a b) (hτ : τ ∈ Icc a b)
    (hside : 0 < D.σ * (τ - p.2)) (hL : T.IsSliceAt τ L) [IsEmpty (Fin m)]
    [IsEmpty (Fin U.numCrossings)]
    (hU : L.IsFilling (.disc (shadowPoint p) r) e U point ends circle) :
    U.numFreeCircles = 1 := by
  set θ := D.σ * (τ - p.2)
  have hσσ : D.σ * D.σ = 1 := by rcases D.sign_σ with e | e <;> rw [e] <;> norm_num
  have hτθ : τ - p.2 = D.σ * θ := by simp only [θ, ← mul_assoc, hσσ, one_mul]
  have hθδ : θ < δ := by
    rcases D.sign_σ with e | e <;> simp only [θ, e] <;> linarith [hτ.1, hτ.2, hp.1, hp.2]
  -- the circle is over the open disc
  have hcircle : ∀ φ : ℝ, D.map (√θ * Real.cos φ, √θ * Real.sin φ) ∈
      L.overDisc (shadowPoint p) r := fun φ => by
    set w : ℝ → ℝ × ℝ := fun s => (s * (√θ * Real.cos φ), s * (√θ * Real.sin φ))
    have hw : ∀ s, (w s).1 ^ 2 + (w s).2 ^ 2 = s ^ 2 * θ := fun s => by
      linear_combination s ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * Real.sq_sqrt hside.le +
        s ^ 2 * θ * Real.sin_sq_add_cos_sq φ
    have ht : ∀ s, (D.point (w s)).2 = p.2 + s ^ 2 * (τ - p.2) := fun s => by
      show p.2 + D.σ * (w s).1 ^ 2 + D.ρ * (w s).2 ^ 2 = _
      rw [hρ, hτθ]
      linear_combination D.σ * hw s
    have hle : ∀ s ∈ Icc (0 : ℝ) 1, (w s).1 ^ 2 + (w s).2 ^ 2 ≤ δ := fun s hs => by
      rw [hw]
      nlinarith [pow_le_one₀ hs.1 hs.2 (n := 2)]
    have hint : ∀ s ∈ Icc (0 : ℝ) 1, (D.point (w s)).2 ∈ Icc a b := fun s hs => by
      rw [ht]
      have h1 := pow_le_one₀ hs.1 hs.2 (n := 2)
      have h2 := sq_nonneg s
      constructor
      · rcases le_total p.2 τ with g | g <;> nlinarith [hτ.1, hp.1]
      · rcases le_total p.2 τ with g | g <;> nlinarith [hτ.2, hp.2]
    have hcont : ContinuousOn (fun s => distSq (shadowPoint p) (D.point (w s)).1) (Icc 0 1) := by
      have hd : ContinuousOn (fun s => D.point (w s)) (Icc 0 1) := fun s hs =>
        (ContinuousAt.comp (hS.mem _ (hle s hs)).2 (by fun_prop)).continuousWithinAt
      have := hd.fst
      unfold distSq
      fun_prop
    have hlt : distSq (shadowPoint p) (D.point (w 1)).1 < r ^ 2 := by
      by_contra hge
      obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc zero_le_one hcont ⟨by
        simp [w, distSq, shadowPoint, Prod.mk_zero_zero, sq_nonneg], not_lt.1 hge⟩
      exact no_rim hS hr hr0 hab hp hρ M (hS.mem _ (hle s hs)).1 (hint s hs) hsr
    simp only [w, one_mul] at hlt
    refine ⟨hL.1.subset (show ((D.map _, τ) : SpaceTime) ∈ T.carrier from ?_), hlt.le⟩
    have := (hS.mem _ (hle 1 (right_mem_Icc.2 zero_le_one))).1
    rwa [show D.point (w 1) = (D.map (√θ * Real.cos φ, √θ * Real.sin φ), τ) from
      Prod.ext (by simp [MorseData.point, w]) (by rw [ht]; ring)] at this
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2
    (hU.numFreeCircles_pos ⟨_, hcircle 0⟩).ne')
  -- all over the disc is on the circle
  set γ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ s =>
    D.map (√θ * Real.cos (2 * Real.pi * s), √θ * Real.sin (2 * Real.pi * s))
  have hγ : ∀ j, ContinuousOn (γ j) (Icc 0 1) := fun j s _ => by
    have h : (√θ * Real.cos (2 * Real.pi * s)) ^ 2 + (√θ * Real.sin (2 * Real.pi * s)) ^ 2 ≤ δ := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hside.le]
      exact hθδ.le
    exact (ContinuousAt.comp (g := fun v => (D.point v).1)
      (f := fun s => (√θ * Real.cos (2 * Real.pi * s), √θ * Real.sin (2 * Real.pi * s)))
      (hS.mem _ h).2.fst (by fun_prop)).continuousWithinAt
  have hcover : L.overDisc (shadowPoint p) r = ⋃ j, γ j '' Icc 0 1 := by
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun j => image_subset_iff.2
      fun s _ => hcircle _)
    have hmem := piece_subset (T := T) hr hr0 hab hp
      (show ((x, τ) : SpaceTime) ∈ T.columnPiece (shadowPoint p) r a b from
        ⟨hL.1.symm.subset hx.1, hx.2, hτ⟩)
    have hpt := hS.point_coord _ hmem
    set v := coord (x, τ)
    have hv : v.1 ^ 2 + v.2 ^ 2 = θ := by
      have h : p.2 + D.σ * v.1 ^ 2 + D.ρ * v.2 ^ 2 = τ := congrArg Prod.snd hpt
      rw [hρ] at h
      rcases D.sign_σ with e | e <;> rw [e] at h <;> simp only [θ, e] <;> linarith
    set z : ℂ := ⟨v.1, v.2⟩
    have hz : ‖z‖ = √θ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hv]
    have hcos : v.1 = √θ * Real.cos z.arg := by rw [← hz, Complex.norm_mul_cos_arg]
    have hsin : v.2 = √θ * Real.sin z.arg := by rw [← hz, Complex.norm_mul_sin_arg]
    refine mem_iUnion.2 ⟨0, Int.fract (z.arg / (2 * Real.pi)),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have hfr : 2 * Real.pi * Int.fract (z.arg / (2 * Real.pi)) =
        z.arg - ⌊z.arg / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [Int.fract]
      field_simp
    simp only [γ, hfr, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, ← hcos, ← hsin]
    exact congrArg Prod.fst hpt
  simpa using hU.numFreeCircles_le (closed := Finset.univ) hγ hcover
    fun j hj => absurd (Finset.mem_univ j) hj

include hS hr hr0 hab hp in
/-- Beside a saddle there is no circle, and the ends of an arc keep the sign of one coordinate
till the critical time. -/
private theorem saddle_side {c₀ : ℝ × ℝ} {R : ℝ} (M : T.ColumnMotion (shadowPoint p) r c₀ R a b)
    {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hτ : τ ∈ Icc a b) (hτp : τ ≠ p.2)
    (hnz : ∀ w, f w = 0 → (D.point w).2 ∈ uIcc p.2 τ → w = 0)
    (hdet : ∀ v w, (D.point v).2 = (D.point w).2 → g v = g w → (0 < f v ↔ 0 < f w) → v = w)
    {x₀ : Fin m → EuclideanSpace ℝ (Fin 3)}
    (hx₀ : ∀ j, ((x₀ j, a) : SpaceTime) ∈ T.carrier ∧ distSq (shadowPoint p) (x₀ j) = r ^ 2)
    (hL : T.IsSliceAt τ L) [IsEmpty (Fin U.numCrossings)]
    (hU : L.IsFilling (.disc (shadowPoint p) r) e U point ends circle)
    (he : ∀ j, (e j).1 = M.spaceAt τ (x₀ j)) :
    U.numFreeCircles = 0 ∧ ∀ j, 0 < f (coord (M.flow (p.2 - a) (x₀ j, a))) ↔
      0 < f (coord (M.flow (p.2 - a) (x₀ (U.stateOtherEnd ∅ j), a))) := by
  have hpI : p.2 ∈ Icc a b := Ioo_subset_Icc_self hp
  have hne : ∀ {q}, q ∈ T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ) →
      q.2 ∈ uIcc p.2 τ → q ≠ p → f (coord q) ≠ 0 := fun {q} hq ht hqp h0 =>
    hqp (eq_of_coord_eq_zero hS hq (hnz _ h0 (by rwa [hS.point_coord q hq])))
  set S₀ : Set (EuclideanSpace ℝ (Fin 3)) → Set SpaceTime := fun S => (fun x => (x, τ)) '' S
  have hS₀ : ∀ {S}, S ⊆ L.overDisc (shadowPoint p) r → IsPreconnected S →
      ∀ {y z}, y ∈ S → z ∈ S → (0 < f (coord (y, τ)) ↔ 0 < f (coord (z, τ))) :=
    fun {S} hsub hpre {y z} hy hz => by
    have hsub' : S₀ S ⊆ T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ) := by
      rintro _ ⟨x, hx, rfl⟩
      exact piece_subset hr hr0 hab hp ⟨hL.1.symm.subset (hsub hx).1, (hsub hx).2, hτ⟩
    refine hS.pos_iff_of_isPreconnected hf (hpre.image _ (by fun_prop)) hsub' ?_
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
    rintro _ ⟨x, hx, rfl⟩
    exact hne (hsub' ⟨x, hx, rfl⟩) right_mem_uIcc fun h => hτp (congrArg Prod.snd h)
  constructor
  · refine hU.numFreeCircles_eq_zero (f := fun x => g (coord (x, τ))) ?_ fun S hsub hpre y hy z hz
      hyz => ?_
    · refine hg.comp_continuousOn (hS.continuousOn.comp (by fun_prop) fun x hx => ?_)
      exact piece_subset hr hr0 hab hp ⟨hL.1.symm.subset hx.1, hx.2, hτ⟩
    · have hy' := hS.point_coord _ (piece_subset (T := T) hr hr0 hab hp
        (show ((y, τ) : SpaceTime) ∈ T.columnPiece (shadowPoint p) r a b from
          ⟨hL.1.symm.subset (hsub hy).1, (hsub hy).2, hτ⟩))
      have hz' := hS.point_coord _ (piece_subset (T := T) hr hr0 hab hp
        (show ((z, τ) : SpaceTime) ∈ T.columnPiece (shadowPoint p) r a b from
          ⟨hL.1.symm.subset (hsub hz).1, (hsub hz).2, hτ⟩))
      have h := hdet _ _ (by rw [hy', hz']) hyz (hS₀ hsub hpre hy hz)
      rw [h, hz'] at hy'
      exact (congrArg Prod.fst hy').symm
  -- along the motion
  have hpath : ∀ j, 0 < f (coord (M.flow (p.2 - a) (x₀ j, a))) ↔
      0 < f (coord ((e j).1, τ)) := fun j => by
    have hτ' : M.flow (τ - a) (x₀ j, a) = ((e j).1, τ) :=
      Prod.ext (he j).symm ((M.flow_time _ _).trans (add_sub_cancel _ _))
    rw [← hτ']
    have hrim : ∀ s ∈ uIcc p.2 τ, M.flow (s - a) (x₀ j, a) ∈ T.carrier ∧
        (M.flow (s - a) (x₀ j, a)).2 = s ∧
          distSq (shadowPoint p) (M.flow (s - a) (x₀ j, a)).1 = r ^ 2 := fun s hs =>
      rim_flow M (hx₀ j).1 (left_mem_Icc.2 (hp.1.trans hp.2).le) (hx₀ j).2
        (uIcc_subset_Icc hpI hτ hs)
    have hsub : (fun s => M.flow (s - a) (x₀ j, a)) '' uIcc p.2 τ ⊆
        T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ) := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := hrim s hs
      exact piece_subset hr hr0 hab hp ⟨h₁, h₃.le, by rw [h₂]; exact uIcc_subset_Icc hpI hτ hs⟩
    refine hS.pos_iff_of_isPreconnected hf (isPreconnected_uIcc.image _
      (M.contDiff_flow.continuous.comp (((continuous_id.sub continuous_const).prodMk
        continuous_const))).continuousOn) hsub ?_
      (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, h₂, h₃⟩ := hrim s hs
    exact hne (hsub ⟨s, hs, rfl⟩) (h₂.symm ▸ hs) fun h => distSq_ne hr0 h h₃
  intro j
  obtain ⟨S, hpre, hsub, h₁, h₂⟩ := hU.exists_preconnected_join j
  rw [hpath, hpath]
  exact hS₀ hsub hpre h₁ h₂

omit hS hr hr0 hab hp in
/-- Four ends with two signs, where one matching keeps the first and the other the second. -/
private theorem false_of_signs {n : ℕ} {A A' : Fin n → Fin n} {u v : Fin n → Bool}
    (hinj : ∀ j k, u j = u k → v j = v k → j = k) (hA : ∀ j, v (A j) = v j)
    (hA' : ∀ j, u (A' j) = u j) (hne : ∀ j, A j ≠ j) (hne' : ∀ j, A' j ≠ j) {i x : Fin n}
    (h₁ : x ≠ i) (h₂ : x ≠ A i) (h₃ : x ≠ A' i) (h₄ : x ≠ A (A' i)) : False := by
  have hu : ∀ j, u (A j) = !u j := fun j =>
    (Bool.eq_not).2 fun h => hne j (hinj _ _ h (hA j))
  have hv : ∀ j, v (A' j) = !v j := fun j =>
    (Bool.eq_not).2 fun h => hne' j (hinj _ _ (hA' j) h)
  cases hx : decide (u x = u i) <;> cases hy : decide (v x = v i) <;>
    simp only [decide_eq_false_iff_not, decide_eq_true_iff, ← Bool.eq_not] at hx hy
  · exact h₄ (hinj _ _ (by rw [hx, hu, hA']) (by rw [hy, hA, hv]))
  · exact h₂ (hinj _ _ (by rw [hx, hu]) (by rw [hy, hA]))
  · exact h₃ (hinj _ _ (by rw [hx, hA']) (by rw [hy, hv]))
  · exact h₁ (hinj _ _ hx hy)

omit hS hr hr0 hab hp in
/-- Coordinates about a critical point can be chosen so that at a saddle the time rises along the
first axis. -/
private theorem exists_coordinates (h : T.IsNondegenerateCriticalPoint p) :
    ∃ D : T.MorseData p, D.ρ = D.σ ∨ D.σ = 1 ∧ D.ρ = -1 := by
  obtain ⟨D⟩ := T.nonempty_morseData h
  rcases D.sign_σ with s | s <;> rcases D.sign_ρ with t | t
  exacts [⟨D, .inl (t.trans s.symm)⟩, ⟨D, .inr ⟨s, t⟩⟩, ⟨D.swap, .inr ⟨t, s⟩⟩,
    ⟨D, .inl (t.trans s.symm)⟩]

omit hS hr hr0 hab hp in
/-- Over the disc of a small column about a non-degenerate critical point alone over its place,
without vertical tangent vector, the tangles have no crossings and the same directions. At an
extremum they have no ends and one circle in all, at a saddle no circle and four ends, joined in
two ways. -/
theorem exists_morseColumn_tangles (hp : T.IsNondegenerateCriticalPoint p)
    (hv : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) :
    ∃ δ > 0, ∀ {r a b : ℝ} {d : ℤ}, T.IsElementaryColumn (shadowPoint p) r a b d → r < δ →
      b - a < δ → p.2 ∈ Ioo a b → ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link →
        T.IsSliceAt b Y.link →
          ∀ K : T.ColumnCut (shadowPoint p) r a b X.drawing Y.drawing,
            IsEmpty (Fin (K.tangle K.discHole).numCrossings) ∧
            IsEmpty (Fin (K.tangle' K.discHole).numCrossings) ∧
            (K.tangle K.discHole).isInward = (K.tangle' K.discHole).isInward ∧
            ((d = 1 ∧ IsEmpty (Fin (K.numEnds K.discHole)) ∧
                ((K.tangle K.discHole).numFreeCircles = 0 ∧
                    (K.tangle' K.discHole).numFreeCircles = 1 ∨
                  (K.tangle K.discHole).numFreeCircles = 1 ∧
                    (K.tangle' K.discHole).numFreeCircles = 0)) ∨
              d = -1 ∧ (K.tangle K.discHole).numFreeCircles = 0 ∧
                (K.tangle' K.discHole).numFreeCircles = 0 ∧
                ∃ i, (K.tangle' K.discHole).stateOtherEnd ∅ i ≠
                    (K.tangle K.discHole).stateOtherEnd ∅ i ∧
                  ∀ x, x = i ∨ x = (K.tangle K.discHole).stateOtherEnd ∅ i ∨
                    x = (K.tangle' K.discHole).stateOtherEnd ∅ i ∨
                    x = (K.tangle K.discHole).stateOtherEnd ∅
                      ((K.tangle' K.discHole).stateOtherEnd ∅ i)) := by
  obtain ⟨D, hD⟩ := exists_coordinates hp
  obtain ⟨coord, δ, hS⟩ := D.exists_isSheetOver hv halone
  refine ⟨δ, hS.pos, fun {r a b d} hel hr hab hpt {X Y} hX hY K => ?_⟩
  have hr0 := hel.radius_pos
  have hpc : p ∈ T.columnPiece (shadowPoint p) r a b :=
    ⟨hp.1.1, by simp [roundDisc, sq_nonneg], Ioo_subset_Icc_self hpt⟩
  obtain ⟨hkind₁, hkind₂⟩ : (D.ρ = D.σ → d = 1) ∧ (D.ρ ≠ D.σ → d = -1) := by
    rcases hel.kind with ⟨-, hI⟩ | ⟨-, hk⟩
    · exact absurd hp.1 (hI.regular p hpc)
    refine ⟨fun hρ => ?_, fun hρ => ?_⟩ <;> rcases hk p hpc hp.1 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h
    · rcases D.sign_σ with e | e
      exacts [absurd ((D.isLocalExtrOn_of_eq hρ).1 e) h'.1,
        absurd ((D.isLocalExtrOn_of_eq hρ).2 e) h'.2]
    · exact (h'.elim (D.not_isLocalExtrOn_of_ne hρ).1 (D.not_isLocalExtrOn_of_ne hρ).2).elim
    · exact h
  have hU := K.isFilling K.discHole
  have hU' := K.isFilling' K.discHole
  have hH := K.isPiece.isHoleList K.discHole
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, ColumnCut.discHole, Fin.append_left,
      PictureHole.map]
    at hU hU' hH
  have hlist : X.link.IsRimList (shadowPoint p) r (K.hole K.discHole) := hH
  have hA : IsEmpty (Fin (K.tangle K.discHole).numCrossings) :=
    isEmpty_crossings hS hr hr0 hab hpt (left_mem_Icc.2 hel.lt.le) hX hU
  have hA' : IsEmpty (Fin (K.tangle' K.discHole).numCrossings) :=
    isEmpty_crossings hS hr hr0 hab hpt (right_mem_Icc.2 hel.lt.le) hY hU'
  refine ⟨hA, hA', funext fun o => (hU.isInward_eq o).trans (hU'.isInward_eq o).symm, ?_⟩
  set x₀ : Fin (K.numEnds K.discHole) → EuclideanSpace ℝ (Fin 3) :=
    fun j => (K.hole K.discHole j).1
  have hx₀ : ∀ j, ((x₀ j, a) : SpaceTime) ∈ T.carrier ∧
      distSq (shadowPoint p) (x₀ j) = r ^ 2 := fun j => by
    obtain ⟨i, s, hs, -⟩ := hlist.1 j
    obtain ⟨θ, -, -, hθ⟩ := hlist.2.2
    refine ⟨hX.1.symm.subset (mem_iUnion.2 ⟨i, s, hs⟩), ?_⟩
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (hθ j)
    show ((K.hole K.discHole j).1 0 - _) ^ 2 + ((K.hole K.discHole j).1 1 - _) ^ 2 = _
    rw [e₁, e₂]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ j)
  rcases hD with hρ | ⟨hσ, hρ⟩
  · -- an extremum
    have : IsEmpty (Fin (K.numEnds K.discHole)) := ⟨fun j => no_rim hS hr hr0 hab hpt hρ K.motion
      (hx₀ j).1 (left_mem_Icc.2 hel.lt.le) (hx₀ j).2⟩
    refine .inl ⟨hkind₁ hρ, this, ?_⟩
    rcases D.sign_σ with e | e
    · exact .inl ⟨numFreeCircles_of_neg hS hr hr0 hab hpt hρ (left_mem_Icc.2 hel.lt.le)
        (by rw [e]; linarith [hpt.1]) hX hU, numFreeCircles_of_pos hS hr hr0 hab hpt hρ K.motion
        (right_mem_Icc.2 hel.lt.le) (by rw [e]; linarith [hpt.2]) hY hU'⟩
    · exact .inr ⟨numFreeCircles_of_pos hS hr hr0 hab hpt hρ K.motion
        (left_mem_Icc.2 hel.lt.le) (by rw [e]; linarith [hpt.1]) hX hU,
        numFreeCircles_of_neg hS hr hr0 hab hpt hρ (right_mem_Icc.2 hel.lt.le)
        (by rw [e]; linarith [hpt.2]) hY hU'⟩
  -- a saddle
  have hdet : ∀ {f g : ℝ}, f ^ 2 = g ^ 2 → (0 < f ↔ 0 < g) → f = g := fun {f g} h hiff => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact h
    · rcases lt_trichotomy g 0 with c | c | c
      · linarith [hiff.1 (by linarith)]
      · linarith
      · linarith [hiff.2 c]
  obtain ⟨hc', hs'⟩ := saddle_side hS hr hr0 hab hpt K.motion (f := Prod.fst) (g := Prod.snd)
    continuous_fst continuous_snd (right_mem_Icc.2 hel.lt.le) hpt.2.ne'
    (fun w h ht => by
      rw [uIcc_of_le hpt.2.le] at ht
      have := ht.1
      simp only [MorseData.point, hσ, hρ, h] at this
      exact Prod.ext h (by
        simpa using le_antisymm (by nlinarith : w.2 ^ 2 ≤ 0) (sq_nonneg w.2)))
    (fun v w ht h hiff => Prod.ext (hdet (by
      simp only [MorseData.point, hσ, hρ, h] at ht
      linarith) hiff) h)
    hx₀ hY hU' fun j => rfl
  obtain ⟨hc, hs⟩ := saddle_side hS hr hr0 hab hpt K.motion (f := Prod.snd) (g := Prod.fst)
    continuous_snd continuous_fst (left_mem_Icc.2 hel.lt.le) hpt.1.ne
    (fun w h ht => by
      rw [uIcc_of_ge hpt.1.le] at ht
      have := ht.2
      simp only [MorseData.point, hσ, hρ, h] at this
      exact Prod.ext (by
        simpa using le_antisymm (by nlinarith : w.1 ^ 2 ≤ 0) (sq_nonneg w.1)) h)
    (fun v w ht h hiff => Prod.ext h (hdet (by
      simp only [MorseData.point, hσ, hρ, h] at ht
      linarith) hiff))
    hx₀ hX hU fun j => (congrFun K.motion.spaceAt_start _).symm
  set w : Fin (K.numEnds K.discHole) → ℝ × ℝ :=
    fun j => coord (K.motion.flow (p.2 - a) (x₀ j, a))
  have hρσ : D.ρ = -D.σ := by rw [hσ, hρ]
  have hat : ∀ j, K.motion.flow (p.2 - a) (x₀ j, a) ∈
      T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ) ∧
      (K.motion.flow (p.2 - a) (x₀ j, a)).2 = p.2 ∧
        distSq (shadowPoint p) (K.motion.flow (p.2 - a) (x₀ j, a)).1 = r ^ 2 := fun j => by
    obtain ⟨h₁, h₂, h₃⟩ := rim_flow K.motion (hx₀ j).1 (left_mem_Icc.2 hel.lt.le) (hx₀ j).2
      (Ioo_subset_Icc_self hpt)
    exact ⟨piece_subset hr hr0 hab hpt ⟨h₁, h₃.le, h₂.symm ▸ Ioo_subset_Icc_self hpt⟩, h₂, h₃⟩
  have hinj : ∀ j k, decide (0 < (w j).1) = decide (0 < (w k).1) →
      decide (0 < (w j).2) = decide (0 < (w k).2) → j = k := fun j k e₁ e₂ => by
    obtain ⟨hj, hjt, hjd⟩ := hat j
    obtain ⟨hk, hkt, hkd⟩ := hat k
    have h := hS.rim_injective hρσ _ hj _ hk hjt hkt (hjd.trans hkd.symm)
      (by simpa [w] using e₁) (by simpa [w] using e₂)
    have h' := K.motion.spaceAt_injective p.2 (congrArg Prod.fst h)
    exact hlist.injective_shadow hr0 (congrArg (fun z => (z 0, z 1)) h')
  -- the surface meets the rim
  obtain ⟨i₀⟩ : Nonempty (Fin (K.numEnds K.discHole)) := by
    obtain ⟨q, hq, hqt, hqd⟩ := hS.exists_rim hρσ r ⟨hr0, hr⟩
    obtain ⟨h₁, h₂, h₃⟩ := rim_flow K.motion hq (hqt.symm ▸ Ioo_subset_Icc_self hpt) hqd
      (left_mem_Icc.2 hel.lt.le)
    have hx : (K.motion.flow (a - q.2) q).1 ∈ X.link.image := hX.1.subset (show
      ((_, a) : SpaceTime) ∈ T.carrier from (Prod.ext rfl h₂.symm :
        ((K.motion.flow (a - q.2) q).1, a) = K.motion.flow (a - q.2) q) ▸ h₁)
    obtain ⟨i, s, hs⟩ : ∃ i s, X.link.curve i s = (K.motion.flow (a - q.2) q).1 := by
      simpa [Link.image] using hx
    exact ⟨(hlist.2.1 i s (by rw [← hs] at h₃; exact h₃)).choose⟩
  refine .inr ⟨hkind₂ (by rw [hσ, hρ]; norm_num), hc, hc', i₀, fun h => ?_, fun x => ?_⟩
  · exact (K.tangle' K.discHole).stateOtherEnd_ne ∅ i₀ (hinj _ _
      (by simpa [w] using (hs' i₀).symm) (by rw [h]; simpa [w] using (hs i₀).symm))
  · by_contra h
    rw [not_or, not_or, not_or] at h
    exact false_of_signs hinj (fun j => by simpa [w] using (hs j).symm)
      (fun j => by simpa [w] using (hs' j).symm)
      (fun j => (K.tangle K.discHole).stateOtherEnd_ne ∅ j)
      (fun j => (K.tangle' K.discHole).stateOtherEnd_ne ∅ j) h.1 h.2.1 h.2.2.1 h.2.2.2

omit hS hr hr0 hab hp in
/-- About a non-degenerate critical point of a fine surface alone over its place there are small
elementary columns with discs and intervals as small as desired. -/
theorem IsFine.exists_morseTangleColumn (hT : T.IsFine) (hp : T.IsNondegenerateCriticalPoint p)
    (hgen : T.IsGenericOver p.2 {shadowPoint p}ᶜ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r a b : ℝ) (d : ℤ), r < δ ∧ p.2 - δ < a ∧ a < p.2 ∧ p.2 < b ∧ b < p.2 + δ ∧
      T.IsElementaryColumn (shadowPoint p) r a b d := by
  have hn : ¬ T.IsGenericOver p.2 univ := fun h =>
    (h.1 p ⟨hp.1.1, rfl, trivial⟩).1 hp.1
  obtain ⟨x, r, a, b, hr, h₁, h₂, h₃, h₄, hx, hcol, hkind⟩ :=
    hT.exists_eventColumn ⟨hp.2.1.1.le, hp.2.1.2.le⟩ hn hδ
  obtain rfl : x = shadowPoint p := by_contra fun hne =>
    hx (hgen.mono fun z hz => by rw [mem_singleton_iff.1 hz]; exact hne)
  suffices ∃ d, T.IsElementaryColumn (shadowPoint p) r a b d from
    this.elim fun d hd => ⟨r, a, b, d, hr, h₁, h₂, h₃, h₄, hd⟩
  rcases hkind with hw | hw
  · exact ⟨0, hcol, .inl ⟨rfl, hw⟩⟩
  obtain ⟨q, -, -, huniq, hcases⟩ := hw.exists_critical
  rcases hcases with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h', -⟩
  · exact ⟨1, hcol, .inr ⟨hw, fun y hy hc => .inl ⟨rfl, huniq y hy hc ▸ .inl h⟩⟩⟩
  · exact ⟨1, hcol, .inr ⟨hw, fun y hy hc => .inl ⟨rfl, huniq y hy hc ▸ .inr h⟩⟩⟩
  · exact ⟨-1, hcol, .inr ⟨hw, fun y hy hc => .inr ⟨rfl, huniq y hy hc ▸ ⟨h, h'⟩⟩⟩⟩

end LinkCobordism

end Canon

end
