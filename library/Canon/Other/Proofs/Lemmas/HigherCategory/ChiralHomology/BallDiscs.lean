import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsAndOpens
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.AffineDiscEmbedding
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Framed embeddings of discs into discs

Rectilinear embeddings of discs into discs are framed embeddings. Conversely the centres of framed
embeddings, with radii small against the room round the centres and the size of the homotopies of
framings near them, are rectilinear embeddings, chosen continuously and pointwise in the parameter.

## Main definitions

* `Canon.BallDiscs.ofRectilinear`, `Canon.BallDiscs.toRectilinear`
-/

open CategoryTheory Set Metric
open scoped unitInterval

namespace Canon

variable {n l l' : ℕ} {X Y : SegalGamma}

/-- The open unit disc as a framed manifold. -/
noncomputable abbrev unitBallManifold (n : ℕ) : FramedSubmanifold n (EuclideanSpace ℝ (Fin n)) :=
  FramedSubmanifold.ofIsOpen (ball 0 1) isOpen_ball

namespace BallDiscs

/-- The tuple of unit discs indexed by a finite pointed set, as copies of the whole disc. -/
noncomputable abbrev tuple (n : ℕ) (Y : SegalGamma) : OpenTuple (unitBallManifold n).carrier :=
  ⟨Y, fun _ ↦ ⊤⟩

/-- A family of framed embeddings of the discs of `X` into those of `Y`. -/
abbrev Family (n : ℕ) (X Y : SegalGamma) (l : ℕ) : Type :=
  DiscsInOpens (unitBallManifold n) X (tuple n Y) l

/-- The discs of `Y` in themselves. -/
noncomputable def idDiscs (n : ℕ) (Y : SegalGamma) (l : ℕ) : Family n Y Y l where
  map := 𝟙 Y
  disc _ _ := FramedEmbeddingFamily.affineDisc isOpen_ball 0 1 one_pos subset_rfl
  inside _ _ _ _ _ _ := trivial
  disjoint _ _ _ _ hne he := absurd (Option.some_injective _ he) hne

/-- Rectilinear embeddings as framed embeddings. -/
noncomputable def ofRectilinear (f : RectilinearFamily n X Y l) : Family n X Y l :=
  (idDiscs n Y l).precomp f

theorem map_ofRectilinear (f : RectilinearFamily n X Y l) :
    (ofRectilinear f).map = f.map :=
  Category.comp_id _

theorem toFun_ofRectilinear (f : RectilinearFamily n X Y l) (i : Fin X.card) (h) (x : Disc n)
    (s : TopologicalSimplex l) :
    (((ofRectilinear f).disc i h).toFun (0 : Fin 1) x s : EuclideanSpace ℝ (Fin n)) =
      f.centre i s + f.radius i s • x.1 := by
  show (0 : EuclideanSpace ℝ (Fin n)) + (1 : ℝ) • (f.centre i s + f.radius i s • x.1) = _
  rw [zero_add, one_smul]

theorem homotopy_ofRectilinear (f : RectilinearFamily n X Y l) (i : Fin X.card) (h) (x : Disc n)
    (s : TopologicalSimplex l) (t : I) :
    ((ofRectilinear f).disc i h).homotopy ((((0 : Fin 1), x), s), t) =
      f.radius i s ^ (t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  show f.radius i s ^ (t : ℝ) • ((1 : ℝ) ^ (t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = _
  rw [Real.one_rpow, one_smul]

theorem ofRectilinear_comap (f : RectilinearFamily n X Y l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    ofRectilinear (f.comap u) = (ofRectilinear f).comap u :=
  DiscsInOpens.ext rfl fun _ _ _ ↦ rfl

/-- The centre of the disc `i`, or `0` when it has no target. -/
noncomputable def centre (d : Family n X Y l) (i : Fin X.card) :
    C(TopologicalSimplex l, EuclideanSpace ℝ (Fin n)) :=
  if h : d.map.toFun i ≠ none then
    ⟨fun s ↦ ((d.disc i h).toFun (0 : Fin 1) ⟨0, mem_ball_self one_pos⟩ s).1, by
      have hc := ((d.disc i h).smooth (0 : Fin 1)).continuousOn.comp_continuous
        (f := fun s : TopologicalSimplex l ↦ ((0 : EuclideanSpace ℝ (Fin n)), s)) (by fun_prop)
        fun s ↦ ⟨mem_ball_self one_pos, mem_univ _⟩
      refine hc.congr fun s ↦ ?_
      exact discExtend_coe _ ⟨0, mem_ball_self one_pos⟩ s⟩
  else ContinuousMap.const _ 0

theorem centre_apply (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (s : TopologicalSimplex l) :
    centre d i s = ((d.disc i h).toFun (0 : Fin 1) ⟨0, mem_ball_self one_pos⟩ s).1 := by
  rw [centre, dif_pos h]
  rfl

theorem centre_of_none (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i = none) :
    centre d i = ContinuousMap.const _ 0 :=
  dif_neg (not_not.2 h)

theorem norm_centre_lt (d : Family n X Y l) (i : Fin X.card) (s : TopologicalSimplex l) :
    ‖centre d i s‖ < 1 := by
  by_cases h : d.map.toFun i ≠ none
  · rw [centre_apply d i h]
    exact mem_ball_zero_iff.1 ((d.disc i h).toFun (0 : Fin 1) ⟨0, mem_ball_self one_pos⟩ s).2
  · simp [centre, dif_neg h]

theorem centre_ne (d : Family n X Y l) {i i' : Fin X.card} (h : d.map.toFun i ≠ none)
    (hne : i ≠ i') (he : d.map.toFun i = d.map.toFun i') (s : TopologicalSimplex l) :
    centre d i s ≠ centre d i' s := by
  rw [centre_apply d i h, centre_apply d i' (he ▸ h)]
  exact fun e ↦ d.disjoint i i' h (he ▸ h) hne he _ _ s (Subtype.ext e)

/-- A compact disc inside the unit disc, with the times of the homotopies of framings. -/
abbrev HalfBall (n : ℕ) : Type := closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) × I

/-- A point of the half disc as one of the disc. -/
noncomputable def halfPoint (q : HalfBall n) : Disc n :=
  ⟨q.1.1, closedBall_subset_ball (by norm_num) q.1.2⟩

theorem continuous_norm_toEuclideanCLM :
    Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A‖ :=
  continuous_norm.comp (LinearMap.continuous_of_finiteDimensional
    { toFun := fun A ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A
      map_add' := map_add _
      map_smul' := fun r A ↦ map_smul _ r A })

/-- The largest operator norm of the matrices of the homotopy of framings of the disc `i` near its
centre, or `0` when it has no target. -/
noncomputable def frameBound (d : Family n X Y l) (i : Fin X.card) :
    C(TopologicalSimplex l, ℝ) :=
  if h : d.map.toFun i ≠ none then
    ⟨fun s ↦ sSup ((fun q : HalfBall n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
        ((d.disc i h).homotopy ((((0 : Fin 1), halfPoint q), s), q.2))‖) '' univ), by
      refine isCompact_univ.continuous_sSup ?_
      exact continuous_norm_toEuclideanCLM.comp ((d.disc i h).homotopy.continuous.comp
        (by unfold halfPoint; fun_prop))⟩
  else ContinuousMap.const _ 0

theorem le_frameBound (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (s : TopologicalSimplex l) (x : Disc n) (hx : ‖x.1‖ ≤ 1 / 2) (t : I) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
      ((d.disc i h).homotopy ((((0 : Fin 1), x), s), t))‖ ≤ frameBound d i s := by
  rw [frameBound, dif_pos h]
  refine le_csSup ?_ ⟨(⟨x.1, mem_closedBall_zero_iff.2 hx⟩, t), mem_univ _, rfl⟩
  refine (isCompact_univ.image ?_).bddAbove
  exact continuous_norm_toEuclideanCLM.comp ((d.disc i h).homotopy.continuous.comp
    (by unfold halfPoint; fun_prop))

theorem frameBound_nonneg (d : Family n X Y l) (i : Fin X.card) (s : TopologicalSimplex l) :
    0 ≤ frameBound d i s := by
  by_cases h : d.map.toFun i ≠ none
  · exact (norm_nonneg _).trans
      (le_frameBound d i h s ⟨0, mem_ball_self one_pos⟩ (by simp) 0)
  · simp [frameBound, dif_neg h]

theorem one_le_frameBound [NeZero n] (d : Family n X Y l) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (s : TopologicalSimplex l) : 1 ≤ frameBound d i s := by
  refine le_trans ?_ (le_frameBound d i h s ⟨0, mem_ball_self one_pos⟩ (by simp) 0)
  rw [FramedEmbeddingFamily.homotopy_zero, map_one, norm_one]

theorem frameBound_of_dim_zero (d : Family 0 X Y l) (i : Fin X.card) (s : TopologicalSimplex l) :
    frameBound d i s = 0 := by
  by_cases h : d.map.toFun i ≠ none
  · rw [frameBound, dif_pos h]
    refine le_antisymm (Real.sSup_le (fun r hr ↦ ?_) le_rfl) (Real.sSup_nonneg fun r hr ↦ ?_) <;>
      obtain ⟨q, -, rfl⟩ := hr
    · exact le_of_eq (norm_eq_zero.2 (Subsingleton.elim _ _))
    · exact norm_nonneg _
  · simp [frameBound, dif_neg h]

open scoped Classical in
/-- The room round the centre `i` of some centres in the unit disc: half the distance to the
nearest other one with the same target, and at most the distance to the boundary. -/
noncomputable def room (t : X ⟶ Y) (c : Fin X.card → EuclideanSpace ℝ (Fin n)) (i : Fin X.card) :
    ℝ :=
  (Finset.univ : Finset (Fin X.card)).inf' ⟨i, Finset.mem_univ i⟩ fun j ↦
    if j ≠ i ∧ t.toFun j = t.toFun i then min (1 - ‖c i‖) (dist (c j) (c i) / 2) else 1 - ‖c i‖

theorem room_le_one_sub_norm (t : X ⟶ Y) (c : Fin X.card → EuclideanSpace ℝ (Fin n))
    (i : Fin X.card) : room t c i ≤ 1 - ‖c i‖ := by
  classical
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (le_of_eq (if_neg fun h ↦ h.1 rfl))

theorem room_add_room_le (t : X ⟶ Y) (c : Fin X.card → EuclideanSpace ℝ (Fin n))
    {i j : Fin X.card} (hne : i ≠ j) (he : t.toFun i = t.toFun j) :
    room t c i + room t c j ≤ dist (c i) (c j) := by
  classical
  have key : ∀ {i j : Fin X.card}, i ≠ j → t.toFun i = t.toFun j →
      room t c j ≤ dist (c i) (c j) / 2 := fun {i j} hne he ↦
    (Finset.inf'_le _ (Finset.mem_univ i)).trans
      (le_of_eq_of_le (if_pos ⟨hne, he⟩) (min_le_right _ _))
  have h := key hne he
  have h' := key hne.symm he.symm
  rw [dist_comm (c j) (c i)] at h'
  linarith

theorem room_pos (t : X ⟶ Y) (c : Fin X.card → EuclideanSpace ℝ (Fin n)) (i : Fin X.card)
    (hi : ‖c i‖ < 1) (hne : ∀ j, j ≠ i → t.toFun j = t.toFun i → c j ≠ c i) :
    0 < room t c i := by
  classical
  refine (Finset.lt_inf'_iff _).2 fun j _ ↦ ?_
  split_ifs with h
  · exact lt_min (sub_pos.2 hi) (half_pos (dist_pos.2 (hne j h.1 h.2)))
  · exact sub_pos.2 hi

/-- The room round a centre depends continuously on the centres. -/
theorem continuous_room {P : Type*} [TopologicalSpace P] (t : X ⟶ Y)
    (c : Fin X.card → C(P, EuclideanSpace ℝ (Fin n))) (i : Fin X.card) :
    Continuous fun p ↦ room t (fun j ↦ c j p) i := by
  classical
  refine Continuous.finset_inf'_apply _ fun j _ ↦ ?_
  split_ifs <;> fun_prop

/-- The radius given to a disc with a target: the room round its centre, divided by a bound of
its homotopy of framings there. -/
noncomputable def smallRadius (d : Family n X Y l) (i : Fin X.card) :
    C(TopologicalSimplex l, ℝ) :=
  if d.map.toFun i = none then ContinuousMap.const _ 1 else
    ⟨fun s ↦ room d.map (fun j ↦ centre d j s) i / (1 + 2 * frameBound d i s),
      (continuous_room d.map (centre d) i).div₀ (by fun_prop) fun s ↦ by
        linarith [frameBound_nonneg d i s]⟩

theorem room_centre_pos (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (s : TopologicalSimplex l) : 0 < room d.map (fun j ↦ centre d j s) i :=
  room_pos _ _ _ (norm_centre_lt d i s) fun _ hj he ↦ (centre_ne d h hj.symm he.symm s).symm

theorem smallRadius_apply (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (s : TopologicalSimplex l) :
    smallRadius d i s = room d.map (fun j ↦ centre d j s) i / (1 + 2 * frameBound d i s) := by
  rw [smallRadius, if_neg h]
  rfl

theorem smallRadius_pos (d : Family n X Y l) (i : Fin X.card) (s : TopologicalSimplex l) :
    0 < smallRadius d i s := by
  by_cases h : d.map.toFun i = none
  · simp [smallRadius, h]
  · rw [smallRadius_apply d i h]
    exact div_pos (room_centre_pos d i h s) (by linarith [frameBound_nonneg d i s])

theorem smallRadius_le_room (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (s : TopologicalSimplex l) :
    smallRadius d i s ≤ room d.map (fun j ↦ centre d j s) i := by
  rw [smallRadius_apply d i h]
  exact div_le_self (room_centre_pos d i h s).le (by linarith [frameBound_nonneg d i s])

theorem smallRadius_mul_frameBound_lt (d : Family n X Y l) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (s : TopologicalSimplex l) :
    smallRadius d i s * frameBound d i s < room d.map (fun j ↦ centre d j s) i := by
  have h0 := room_centre_pos d i h s
  have hb := frameBound_nonneg d i s
  rw [smallRadius_apply d i h, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

/-- In positive dimensions the small radius is at most `1 / 2`. -/
theorem smallRadius_le_half [NeZero n] (d : Family n X Y l) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (s : TopologicalSimplex l) : smallRadius d i s ≤ 1 / 2 := by
  have h₁ := room_le_one_sub_norm d.map (fun j ↦ centre d j s) i
  have hb := one_le_frameBound d i h s
  rw [smallRadius_apply d i h, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (centre d i s)]

/-- A disc scaled by the small radius lies in the half disc. -/
theorem norm_smallRadius_smul_le (d : Family n X Y l) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (s : TopologicalSimplex l) (x : Disc n) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ smallRadius d i s) : ‖a • x.1‖ ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (a • x.1) 0, norm_zero]
    norm_num
  · have : NeZero n := ⟨hn.ne'⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    nlinarith [smallRadius_le_half d i h s, mem_ball_zero_iff.1 x.2, norm_nonneg x.1]

/-- The centres with small radii, as rectilinear embeddings. -/
noncomputable def toRectilinear (d : Family n X Y l) : RectilinearFamily n X Y l where
  map := d.map
  centre := centre d
  radius := smallRadius d
  radius_pos := smallRadius_pos d
  inside i s h := by
    linarith [smallRadius_le_room d i h s,
      room_le_one_sub_norm d.map (fun j ↦ centre d j s) i]
  separated i j s hne h he :=
    le_trans (add_le_add (smallRadius_le_room d i h s) (smallRadius_le_room d j (he ▸ h) s))
      (room_add_room_le d.map (fun j ↦ centre d j s) hne he)
  centre_of_none := centre_of_none d
  radius_of_none i h := if_pos h
  radius_of_dim_zero hn i := by
    subst hn
    by_cases h : d.map.toFun i = none
    · exact if_pos h
    refine ContinuousMap.ext fun s ↦ ?_
    rw [smallRadius_apply d i h, frameBound_of_dim_zero, mul_zero, add_zero, div_one]
    refine le_antisymm ((room_le_one_sub_norm _ _ i).trans (sub_le_self _ (norm_nonneg _))) ?_
    classical
    refine Finset.le_inf' _ _ fun j _ ↦ ?_
    split_ifs with hj
    · exact absurd (Subsingleton.elim (centre d j s) (centre d i s))
        (centre_ne d h hj.1.symm hj.2.symm s).symm
    · simp [Subsingleton.elim (centre d i s) 0]

theorem toRectilinear_comap (d : Family n X Y l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    toRectilinear (d.comap u) = (toRectilinear d).comap u := by
  have hc : ∀ i, centre (d.comap u) i = (centre d i).comp u := fun i ↦ by
    by_cases h : d.map.toFun i = none
    · rw [centre_of_none (d.comap u) i h, centre_of_none d i h]
      rfl
    · exact ContinuousMap.ext fun s ↦
        (centre_apply (d.comap u) i h s).trans (centre_apply d i h (u s)).symm
  have hb : ∀ i, frameBound (d.comap u) i = (frameBound d i).comp u := fun i ↦ by
    by_cases h : d.map.toFun i = none
    · rw [frameBound, dif_neg (not_not.2 (show (d.comap u).map.toFun i = none from h)),
        frameBound, dif_neg (not_not.2 h)]
      rfl
    · rw [frameBound, dif_pos (show (d.comap u).map.toFun i ≠ none from h), frameBound, dif_pos h]
      rfl
  refine RectilinearFamily.ext rfl (funext hc) (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
  show smallRadius (d.comap u) i s = smallRadius d i (u s)
  by_cases h : d.map.toFun i = none
  · simp [smallRadius, show (d.comap u).map.toFun i = none from h, h]
  · rw [smallRadius_apply (d.comap u) i h, smallRadius_apply d i h, hb]
    simp only [hc, ContinuousMap.comp_apply]
    rfl

end BallDiscs

end Canon
