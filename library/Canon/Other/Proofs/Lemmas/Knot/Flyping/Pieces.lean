import Canon.Other.Proofs.Lemmas.Knot.Flyping.Excess

/-!
# The potentials of the pieces of a state

A piece consists of curves of both spheres tied together by the chords in black faces. The
weights that are one on a piece and zero elsewhere have integer potentials whose difference is a
function of the black faces. When the excess is as large as it can be these functions separate
the vectors of sum zero on the black faces.

## Main results

* `Canon.Flyping.State.exists_piecePotential_jump`: potentials that do not jump where one piece
  is in both spheres.
* `Canon.Flyping.State.exists_piecePotential`
-/

namespace Canon.Flyping.State

universe u

open Finset

variable {C : Type u} {F : Frame C} {S : State F}

/-- Two indicators differ in at most two places. -/
theorem sum_sq_indicator_sub_le {P : Type*} [Fintype P] [DecidableEq P] (a b : P) :
    ∑ i, ((if a = i then 1 else 0) - (if b = i then 1 else 0) : ℤ) ^ 2 ≤ 2 := by
  refine le_trans (Finset.sum_le_sum (g := fun i =>
    (if a = i then 1 else 0) + (if b = i then 1 else 0)) fun i _ => ?_) (le_of_eq ?_)
  · split_ifs <;> norm_num
  · simp [Finset.sum_add_distrib]

section Cast

variable {R R' : Type*} [CommRing R] [CommRing R'] {ε : S.Gap → R} {x : S.TopPoint → R}
  {y : S.Point → R} {h : S.Gap → R}

/-- A ring homomorphism commutes with the potential on black gaps. -/
theorem map_bottomHole (f : R →+* R') (g : S.Gap) :
    S.bottomHole (S.bandJump (fun g => f (ε g)) fun a => f (y a)) (fun g => f (h g)) g =
      f (S.bottomHole (S.bandJump ε y) h g) := by
  rcases g with ⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩
  · simp only [Marks.bottomHole, bandJump, map_sub]
    split_ifs <;> simp
  · rfl
  · rfl

/-- A ring homomorphism carries a potential of the upper sphere to one. -/
theorem IsTopPotential.map (f : R →+* R') (hh : S.IsTopPotential ε x h) :
    S.IsTopPotential (fun g => f (ε g)) (fun a => f (x a)) fun g => f (h g) where
  step a b hab := congrArg f (hh.step a b hab)
  faceSeam g g' hg := congrArg f (hh.faceSeam g g' hg)
  holeSeam g g' hg := congrArg f (hh.holeSeam g g' hg)
  glue g g' hg := congrArg f (hh.glue g g' hg)
  face p := by simp only [hh.face p, map_add, map_mul]
  hole p := by simp only [hh.hole p, map_add, map_mul]

/-- A ring homomorphism carries a potential of the lower sphere to one. -/
theorem IsBottomPotential.map (f : R →+* R') (hh : S.IsBottomPotential ε y h) :
    S.IsBottomPotential (fun g => f (ε g)) (fun a => f (y a)) fun g => f (h g) where
  step a b hab := congrArg f (hh.step a b hab)
  faceSeam g g' hg := congrArg f (hh.faceSeam g g' hg)
  holeSeam g g' hg := by rw [map_bottomHole, map_bottomHole, hh.holeSeam g g' hg]
  glue e j i hi := congrArg f (hh.glue e j i hi)
  face p := by simp only [hh.face p, map_sub, map_mul]
  hole p := by rw [map_bottomHole, map_bottomHole, hh.hole p, map_add, map_mul]

/-- When weights are combinations of others, so are the differences of their potentials on the
black faces, up to a constant. -/
theorem hole_sub_eq_of_combination [Fintype C] (hF : F.IsSpherical) {P : Type*}
    [Fintype P] (c : P → R) (xs : P → S.TopPoint → R) (ys : P → S.Point → R)
    (hs hs' : P → S.Gap → R) {h' : S.Gap → R} (htop : ∀ i, S.IsTopPotential ε (xs i) (hs i))
    (hbot : ∀ i, S.IsBottomPotential ε (ys i) (hs' i)) (hh : S.IsTopPotential ε x h)
    (hh' : S.IsBottomPotential ε y h') (hx : ∀ a, x a = ∑ i, c i * xs i a)
    (hy : ∀ a, y a = ∑ i, c i * ys i a) (k l : C × Bool) :
    (h (.corner k 0) - S.bottomHole (S.bandJump ε y) h' (.corner k 0)) -
        ∑ i, c i * (hs i (.corner k 0) -
          S.bottomHole (S.bandJump ε (ys i)) (hs' i) (.corner k 0)) =
      (h (.corner l 0) - S.bottomHole (S.bandJump ε y) h' (.corner l 0)) -
        ∑ i, c i * (hs i (.corner l 0) -
          S.bottomHole (S.bandJump ε (ys i)) (hs' i) (.corner l 0)) := by
  let D : C × Bool →
      ((S.TopPoint → R) × (S.Point → R) × (S.Gap → R) × (S.Gap → R)) →ₗ[R] R := fun k =>
    { toFun := fun q => q.2.2.1 (.corner k 0) -
        S.bottomHole (S.bandJump ε q.2.1) q.2.2.2 (.corner k 0)
      map_add' := fun q q' => by
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, bottomHole_add]
        ring
      map_smul' := fun a q => by
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, bottomHole_smul,
          RingHom.id_apply]
        ring }
  let q : P → (S.TopPoint → R) × (S.Point → R) × (S.Gap → R) × (S.Gap → R) := fun i =>
    (xs i, ys i, hs i, hs' i)
  let z := (x, y, h, h') - ∑ i, c i • q i
  have hz : z ∈ S.potentialSpace ε :=
    sub_mem ⟨hh, hh'⟩ (sum_mem fun i _ => Submodule.smul_mem _ _ ⟨htop i, hbot i⟩)
  have hz1 : z.1 = 0 := funext fun a => by
    simp [z, q, Prod.fst_sum, hx a]
  have hz2 : z.2.1 = 0 := funext fun a => by
    simp [z, q, Prod.fst_sum, Prod.snd_sum, hy a]
  have hconst : D k z = D l z := by
    have h1 := hz.1
    have h2 := hz.2
    rw [hz1] at h1
    rw [hz2] at h2
    have hb : ∀ k, S.bottomHole (S.bandJump ε z.2.1) z.2.2.2 (.corner k 0) =
        z.2.2.2 (.corner (k.1, !k.2) 0) := fun k => by
      simp [Marks.bottomHole, bandJump, hz2]
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hb]
    rw [h1.const hF (.corner k 0) (.corner l 0),
      h2.const hF (.corner (k.1, !k.2) 0) (.corner (l.1, !l.2) 0)]
  simp only [z, map_sub, map_sum, map_smul, smul_eq_mul] at hconst
  exact hconst

end Cast

/-- Curves of both spheres are in one piece when chords in black faces tie them together. -/
def PieceStep (S : State F) : S.TopPoint ⊕ S.Point → S.TopPoint ⊕ S.Point → Prop
  | .inl a, .inl b => S.TopStep (.inl a) (.inl b)
  | .inr a, .inr b => S.BottomStep a b
  | .inl a, .inr b => ∃ p, a = S.holeTop p ∧ b = .inl (S.holeBottom p)
  | .inr _, .inl _ => False

/-- On a spherical frame a state whose chords do not cross and whose excess is at least the
number of black faces less one has potentials of pieces that separate the vectors of sum zero on
the black faces and do not jump at a point with one piece in both spheres. -/
theorem exists_piecePotential_jump [Fintype C] (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    (he : (F.numBlack : ℤ) - 1 ≤ S.excess) :
    ∃ (P : Type u) (_ : Fintype P) (V : S.toArcSystem.PiecePotential P), ∀ i (p : S.FaceItem),
      Relation.EqvGen S.PieceStep (.inl (.inl p)) (.inr (.inl (.inl p))) →
        V.upper i (S.faceBefore p) + V.lower i (S.faceBefore p) =
          V.upper i (S.faceAfter p) + V.lower i (S.faceAfter p) := by
  classical
  obtain ⟨σ, hε⟩ := exists_parity hF hS
  let P := Quotient (Relation.EqvGen.setoid S.PieceStep)
  let piece : S.TopPoint ⊕ S.Point → P := fun a => Quotient.mk _ a
  have hrel : ∀ {a b}, S.PieceStep a b → piece a = piece b := fun h =>
    Quotient.sound (Relation.EqvGen.rel _ _ h)
  let _ : Fintype P := Fintype.ofFinite P
  let xs : P → S.TopPoint → ℤ := fun i a => if piece (.inl a) = i then 1 else 0
  let ys : P → S.Point → ℤ := fun i b => if piece (.inr b) = i then 1 else 0
  choose hs htop using fun i => exists_isTopPotential hF hε (xs i) fun a b hab => by
    simp only [xs, hrel (a := .inl a) (b := .inl b) hab]
  choose hs' hbot using fun i => exists_isBottomPotential hF hε (ys i) fun a b hab => by
    simp only [ys, hrel (a := .inr a) (b := .inr b) hab]
  have hxy : ∀ i p, xs i (S.holeTop p) = ys i (.inl (S.holeBottom p)) := fun i p => by
    simp only [xs, ys, hrel (a := .inl (S.holeTop p)) (b := .inr (.inl (S.holeBottom p)))
      ⟨p, rfl, rfl⟩]
  let D : P → S.Gap → ℤ := fun i g =>
    hs i g - S.bottomHole (S.bandJump (fun g => 1 - 2 * σ g) (ys i)) (hs' i) g
  let hole : P → F.BlackFace → ℤ := fun i r => D i (.corner r.out 0)
  have hD : ∀ i, (∀ k j, D i (.corner k j) = hole i (F.blackFace k)) ∧
      ∀ e j, D i (.blackSide e j) = hole i (F.blackFace e) := by
    intro i
    obtain ⟨hc, hb, hk⟩ := (htop i).sub_bottomHole (hbot i) (hxy i)
    exact ⟨fun k j => (hc k j).trans (hk k _ (Quotient.out_eq _).symm),
      fun e j => (hb e j).trans (hk e _ (Quotient.out_eq _).symm)⟩
  refine ⟨P, inferInstance, {
    upper := hs
    lower := hs'
    hole := hole
    upper_eq_of_faceStep := fun i g g' h => (htop i).eq_of_topRegionStep hS hε (.inl h)
    lower_eq_of_faceStep := fun i g g' h => (hbot i).eq_of_faceStep hS hε h
    hole_corner := fun i k hb j => ?_
    hole_endpoint := fun i p => ?_
    band_corner := fun i c hb => ?_
    band_norm := fun c hb => ?_
    endpoint_norm := fun p => ?_
    sum_hole := fun r r' => ?_
    separates := fun K _ v hv0 hv => ?_ }, fun i p hp => ?_⟩
  · rw [← (hD i).1 k j]
    simp [D, Marks.bottomHole, hb]
  · obtain ⟨e, j⟩ := p
    have hi : (j : ℕ) + (if S.band e.1 then 1 else 0) < S.numLetters e + 1 := by
      have := j.isLt
      rw [S.numLetters_of_ne (by simp only [Marks.listLength]; omega)]
      simp only [Marks.listLength]
      omega
    rw [← (hD i).2 e ⟨_, hi⟩, (hbot i).glue e j ⟨_, hi⟩ rfl,
      ← (htop i).glue _ _ (.rung e ⟨_, hi⟩ j.succ
        (by have := j.isLt; simp only [Marks.listLength]; omega)
        (by simp only [Fin.val_succ]; omega))]
    rfl
  · rw [show hs i (.corner (c, true) 0) = hs i (.corner (c, false) 0) from
        (htop i).corner_band (k := (c, false)) hb,
      show hs' i (.corner (c, true) 0) = hs' i (.corner (c, false) 0) from
        (hbot i).corner_band hε (k := (c, false)) hb]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (sum_sq_indicator_sub_le (piece (.inr (.inr ⟨(c, false), hb⟩)))
        (piece (.inr (.inr ⟨(c, true), hb⟩))))
    have h1 : hs i (.corner (c, true) 0) = hs i (.corner (c, false) 0) :=
      (htop i).corner_band (k := (c, false)) hb
    have h2 : hs' i (.corner (c, true) 0) = hs' i (.corner (c, false) 0) :=
      (hbot i).corner_band hε (k := (c, false)) hb
    have h3 : 1 - 2 * σ (.corner (c, true) 0) = 1 - 2 * σ (.corner (c, false) 0) :=
      hε.corner_flip_band (k := (c, false)) hb
    have eF : D i (.corner (c, false) 0) = hs i (.corner (c, false) 0) -
        (hs' i (.corner (c, true) 0) -
          (1 - 2 * σ (.corner (c, false) 0)) * ys i (.inr ⟨(c, false), hb⟩)) := by
      simp only [D, Marks.bottomHole, dif_pos hb, bandJump]
      rfl
    have eT : D i (.corner (c, true) 0) = hs i (.corner (c, true) 0) -
        (hs' i (.corner (c, false) 0) -
          (1 - 2 * σ (.corner (c, true) 0)) * ys i (.inr ⟨(c, true), hb⟩)) := by
      simp only [D, Marks.bottomHole, dif_pos hb, bandJump]
      rfl
    rw [← (hD i).1 (c, false) 0, ← (hD i).1 (c, true) 0, eF, eT, h1, h2, h3]
    simp only [ys]
    linear_combination ((if piece (.inr (.inr ⟨(c, false), hb⟩)) = i then 1 else 0) -
      (if piece (.inr (.inr ⟨(c, true), hb⟩)) = i then (1 : ℤ) else 0)) ^ 2 *
        hε.mul_self (.corner (c, false) 0)
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (sum_sq_indicator_sub_le (piece (.inl (.inl (.inl p))))
        (piece (.inr (.inl (.inl (.inl p))))))
    rw [(htop i).face (.inl p), (hbot i).face (.inl p)]
    simp only [xs, ys]
    linear_combination ((if piece (.inl (.inl (.inl p))) = i then 1 else 0) -
      (if piece (.inr (.inl (.inl (.inl p)))) = i then (1 : ℤ) else 0)) ^ 2 *
        hε.mul_self (S.faceBefore (.inl p))
  · obtain ⟨hp, hp'⟩ := isPotential_parity hε
    have key := hole_sub_eq_of_combination hF (fun _ => 1) xs ys hs hs' htop hbot hp hp'
      (fun a => by
        rw [Finset.sum_eq_single (piece (.inl a)) (fun j _ hj => by simp [xs, hj.symm]) (by simp)]
        simp [xs])
      (fun a => by
        rw [Finset.sum_eq_single (piece (.inr a)) (fun j _ hj => by simp [ys, hj.symm]) (by simp)]
        simp [ys])
      r.out r'.out
    have h0 : ∀ τ : S.Gap → ℤ, (∀ k i, τ (.corner k i) = 1 - σ (.corner k i)) →
        ∀ k : C × Bool, σ (.corner k 0) -
          S.bottomHole (S.bandJump (fun g => 1 - 2 * σ g) 1) τ (.corner k 0) = 0 := by
      intro τ hτ k
      simp only [Marks.bottomHole, hτ]
      split_ifs with hb
      · have h := hε.corner_flip_band hb
        simp only [bandJump, Pi.one_apply, mul_one] at h ⊢
        omega
      · have h := hε.corner_flip_open (Bool.eq_false_iff.2 hb) 0
        omega
    rw [h0 _ (fun _ _ => rfl), h0 _ (fun _ _ => rfl)] at key
    simp only [one_mul, zero_sub, neg_inj] at key
    exact key
  · have hεK := hε.map (Int.castRingHom K)
    funext r₀
    obtain ⟨x, y, h, h', hh, hh', hxy', hd⟩ :=
      exists_hole_eq hF hS hεK he (Pi.single r₀ 1)
    have hX : ∀ a, Sum.elim x y (piece a).out = Sum.elim x y a := fun a =>
      congrArg (Quot.lift (Sum.elim x y) (by
        rintro (a | a) (b | b) hab
        · exact hh.step a b hab
        · obtain ⟨p, rfl, rfl⟩ := hab
          exact hxy' p
        · exact hab.elim
        · exact hh'.step a b hab)) (Quot.eqvGen_sound (Quotient.exact (Quotient.out_eq (piece a))))
    let c : P → K := fun i => Sum.elim x y i.out
    obtain ⟨k₀⟩ := hF.nonempty
    have key := fun r : F.BlackFace => hole_sub_eq_of_combination hF c
      (fun i a => Int.castRingHom K (xs i a)) (fun i a => Int.castRingHom K (ys i a))
      (fun i g => Int.castRingHom K (hs i g)) (fun i g => Int.castRingHom K (hs' i g))
      (fun i => (htop i).map _) (fun i => (hbot i).map _) hh hh'
      (fun a => by
        rw [Finset.sum_eq_single (piece (.inl a)) (fun j _ hj => by simp [xs, hj.symm]) (by simp)]
        simp [xs, c, hX])
      (fun a => by
        rw [Finset.sum_eq_single (piece (.inr a)) (fun j _ hj => by simp [ys, hj.symm]) (by simp)]
        simp [ys, c, hX])
      r.out k₀
    simp only [map_bottomHole, ← map_sub, hd, Quotient.out_eq] at key
    set t := (Pi.single r₀ 1 : F.BlackFace → K) (F.blackFace k₀) -
      ∑ i, c i * Int.castRingHom K (hs i (.corner k₀ 0) -
        S.bottomHole (S.bandJump (fun g => 1 - 2 * σ g) (ys i)) (hs' i) (.corner k₀ 0))
    have hr : ∀ r, (Pi.single r₀ 1 : F.BlackFace → K) r = (∑ i, c i * (hole i r : K)) + t :=
      fun r => by
        have h := key r
        simp only [hole, D, eq_intCast] at h ⊢
        linear_combination h
    calc v r₀ = ∑ r, v r * (Pi.single r₀ 1 : F.BlackFace → K) r := by simp [Pi.single_apply]
      _ = ∑ i, c i * ∑ r, v r * (hole i r : K) + (∑ r, v r) * t := by
          simp only [hr, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine congrArg (· + _)
            (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_)
          ring
      _ = 0 := by simp [hv, hv0]
  · have he : xs i (.inl p) = ys i (.inl (.inl p)) := by
      simp only [xs, ys, show piece (.inl (.inl p)) = piece (.inr (.inl (.inl p))) from
        Quotient.sound hp]
    show hs i _ + hs' i _ = hs i _ + hs' i _
    rw [(htop i).face p, (hbot i).face p, he]
    ring

/-- **The potentials of the pieces.** On a spherical frame a state whose chords do not cross and
whose excess is at least the number of black faces less one has potentials of pieces that
separate the vectors of sum zero on the black faces. -/
theorem exists_piecePotential [Fintype C] (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    (he : (F.numBlack : ℤ) - 1 ≤ S.excess) :
    ∃ (P : Type u) (_ : Fintype P), Nonempty (S.toArcSystem.PiecePotential P) :=
  let ⟨P, hP, V, _⟩ := exists_piecePotential_jump hF hS he
  ⟨P, hP, ⟨V⟩⟩

end Canon.Flyping.State
