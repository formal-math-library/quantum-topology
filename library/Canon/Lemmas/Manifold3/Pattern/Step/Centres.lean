/-
Centres of the faces of a bent surface in a child of a tree of pieces.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.CellPiece
import Canon.Lemmas.Kleinian.Gluing.Pairing.Flags
import Canon.Lemmas.Manifold3.Pattern.ChildPattern
import Canon.Lemmas.Manifold3.Pattern.Step.EdgeClass
import Canon.Lemmas.Manifold3.Pattern.Step.FacePoint

/-!
# Centres of the new faces of a child

A new face with trivial stabiliser has finitely many sides and gets the foot of the base point as
its centre; one with a nontrivial stabiliser has infinitely many and gets the null vector of its
point.  Chosen once in each orbit and carried along, these are centres, moved with the faces, of
the bent surfaces of all edges leaving the vertex.  An ideal centre is on no other new face of
its edge, as two such faces share no nontrivial symmetry.

## Main definitions

* `Manifold3.Pattern.Realisation.IsFaceCentre`: a centre of one face.

## Main results

* `Manifold3.Pattern.Realisation.exists_equivariant_centre`: centres moved with the faces.
* `Manifold3.Pattern.TreeOfPieces.exists_centres`: the frames of the edges at a vertex.
-/

open Set Hyperbolic Hyperbolic.UpperHalfSpace
open scoped OnePoint

noncomputable section

namespace Hyperbolic.RightAngledWalls

/-- Two planes of product at most minus one have nonnegative sum on future vectors of nonpositive
square. -/
theorem lorentz_add_nonneg_of_nonpos {ι : Type*} (P : RightAngledWalls ι) {i j : ι}
    (h : (P.wall i).inner (P.wall j) ≤ -1) {X : Fin 4 → ℝ} (hX : lorentz X X ≤ 0) (h0 : 0 < X 0) :
    0 ≤ lorentz (P.wall i).normalVector X + lorentz (P.wall j).normalVector X := by
  set v := -((P.wall i).normalVector + (P.wall j).normalVector)
  have hv : lorentz v v ≤ 0 := by
    simp only [v, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply, neg_neg,
      Wall.lorentz_normalVector_self, ← Wall.inner_eq_lorentz, neg_add_rev,
      Wall.inner_comm (P.wall j) (P.wall i)]
    linarith
  have hb : lorentz v (toHyperboloid P.base) < 0 := by
    have h1 := P.value_base_pos i
    have h2 := P.value_base_pos j
    rw [Wall.value_eq_lorentz] at h1 h2
    simp only [v, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply]
    linarith
  have hv0 := zero_lt_of_lorentz_neg hv (by rw [lorentz_toHyperboloid_self]; norm_num)
    (toHyperboloid_zero_pos _).le hb
  have := lorentz_nonpos_of_future hv hv0.le hX h0.le
  simp only [v, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply] at this
  linarith

end Hyperbolic.RightAngledWalls

namespace Manifold3.Pattern.Realisation

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} (R : Realisation G D σ) {n : F} {w : Fin 4 → ℝ}

/-- A centre of a face: on its plane, on no side, fixed by its stabiliser, ideal exactly when
this is nontrivial. -/
structure IsFaceCentre (n : F) (w : Fin 4 → ℝ) : Prop where
  /-- It is on the plane of the face. -/
  eq_zero : lorentz (R.wall n).normalVector w = 0
  /-- It points to the future. -/
  future : 0 < w 0 ∧ lorentz w w ≤ 0
  /-- It is on no side. -/
  pos : ∀ a, D.Adj n a → 0 < lorentz (R.wall a).normalVector w
  /-- Its heights over the sides are bounded. -/
  bdd : ∃ M, ∀ a, D.Adj n a → lorentz (R.wall a).normalVector w ≤ M
  /-- The stabiliser fixes it. -/
  fixed : ∀ g : G, g • n = n → lorentzMap (R.φ g) w = w
  /-- It is ideal exactly when the stabiliser is nontrivial. -/
  null_iff : lorentz w w = 0 ↔ ∃ g : G, g ≠ 1 ∧ g • n = n

/-- The plane of the image face has the image vector. -/
theorem normalVector_smul (g : G) (x : F) :
    (R.wall (g • x)).normalVector = lorentzMap (R.φ g) (R.wall x).normalVector :=
  Wall.normalVector_eq_lorentzMap (R.value_smul g x)

variable {R} in
/-- An image of a centre is a centre of the image face. -/
theorem IsFaceCentre.smul (hw : R.IsFaceCentre n w) (hinv : CoxeterExtension.IsInvariant G D)
    (g : G) : R.IsFaceCentre (g • n) (lorentzMap (R.φ g) w) := by
  have hadj : ∀ {a}, D.Adj (g • n) a → D.Adj n (g⁻¹ • a) := fun {a} h => by
    have := hinv g⁻¹ h
    rwa [inv_smul_smul] at this
  have hval : ∀ a, lorentz (R.wall a).normalVector (lorentzMap (R.φ g) w) =
      lorentz (R.wall (g⁻¹ • a)).normalVector w := fun a => by
    conv_lhs => rw [← smul_inv_smul g a, R.normalVector_smul, lorentz_lorentzMap]
  refine ⟨?_, ⟨Kleinian.Gluing.Pairing.lorentzMap_zero_pos _ hw.future.2 hw.future.1, ?_⟩, fun a ha => ?_, ?_,
    fun h hh => ?_, ?_⟩
  · rw [hval, inv_smul_smul]; exact hw.eq_zero
  · rw [lorentz_lorentzMap]; exact hw.future.2
  · rw [hval]; exact hw.pos _ (hadj ha)
  · obtain ⟨M, hM⟩ := hw.bdd
    exact ⟨M, fun a ha => by rw [hval]; exact hM _ (hadj ha)⟩
  · have hk : (g⁻¹ * h * g) • n = n := by rw [mul_smul, mul_smul, hh, inv_smul_smul]
    conv_rhs => rw [← hw.fixed _ hk]
    rw [← lorentzMap_mul, ← lorentzMap_mul, ← map_mul, ← map_mul]
    congr 3
    group
  · rw [lorentz_lorentzMap, hw.null_iff]
    constructor
    · rintro ⟨h, hne, hh⟩
      refine ⟨g * h * g⁻¹, fun e => hne ?_, ?_⟩
      · rwa [mul_inv_eq_one, mul_eq_left] at e
      · rw [mul_smul, mul_smul, inv_smul_smul, hh]
    · rintro ⟨h, hne, hh⟩
      refine ⟨g⁻¹ * h * g, fun e => hne ?_, ?_⟩
      · rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at e
      · rw [mul_smul, mul_smul, hh, inv_smul_smul]

variable {R} in
/-- A centre is in the closed chamber. -/
theorem IsFaceCentre.nonneg (hw : R.IsFaceCentre n w) (x : F) :
    0 ≤ lorentz (R.wall x).normalVector w := by
  by_cases hx : D.Adj n x
  · exact (hw.pos x hx).le
  rcases eq_or_ne n x with rfl | hne
  · exact hw.eq_zero.ge
  have h : 0 ≤ lorentz (R.wall n).normalVector w + lorentz (R.wall x).normalVector w :=
    R.walls.lorentz_add_nonneg_of_nonpos (R.inner_le n x hne hx) hw.future.2 hw.future.1
  rw [hw.eq_zero, zero_add] at h
  exact h

variable {R} in
/-- An ideal centre is the null vector of a fixed point. -/
theorem IsFaceCentre.exists_point (hw : R.IsFaceCentre n w) (h0 : lorentz w w = 0) :
    ∃ (q : OnePoint ℂ) (c : ℝ), 0 < c ∧ w = c • nullLift q ∧ (R.wall n).idealValue q = 0 ∧
      ∀ g : G, g • n = n → sphereMap (R.φ g) q = q := by
  obtain ⟨c, hc, he⟩ := exists_smul_nullLift h0 hw.future.1
  refine ⟨_, c, hc, he, ?_, fun g hg => ?_⟩
  · have h := hw.eq_zero
    rw [he, map_smul, smul_eq_mul, mul_eq_zero] at h
    rw [Wall.idealValue_eq_lorentz, h.resolve_left hc.ne', mul_zero]
  · have h := hw.fixed g hg
    rw [he, map_smul] at h
    rw [← nullPoint_lorentzMap, smul_right_injective _ hc.ne' h, nullPoint_nullLift]

variable (htf : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1)
  (hfree : ∀ a, D.Adj n a → ∀ g : G, g • n = n → g • a = a → g = 1)
  (hcomm : ∀ g g' : G, g • n = n → g' • n = n → g * g' = g' * g)
  (hfin : ∃ E : Finset (F × F), ∀ a b, D.Adj a b → ∃ g : G, (g • a, g • b) ∈ E)
  (hnb : ∃ a, D.Adj n a)
  (hlink : ∀ a b, D.Adj n a → D.Adj n b → Relation.ReflTransGen (IsCorner D n) a b)

include hfin in
/-- An invariant function on the neighbours of a face takes finitely many values. -/
theorem finite_image_neighbours {β : Type*} (f : F → β)
    (hf : ∀ g : G, g • n = n → ∀ a, f (g • a) = f a) : (f '' {a | D.Adj n a}).Finite := by
  obtain ⟨E, hE⟩ := hfin
  refine (E.finite_toSet.biUnion fun e _ => Set.Subsingleton.finite
    (s := f '' {a | ∃ g : G, (g • n, g • a) = e}) ?_).subset ?_
  · rintro _ ⟨a, ⟨g, hg⟩, rfl⟩ _ ⟨b, ⟨g', rfl⟩, rfl⟩
    rw [Prod.mk.injEq] at hg
    have hk : (g'⁻¹ * g) • n = n := by rw [mul_smul, hg.1, inv_smul_smul]
    rw [← hf _ hk a, mul_smul, hg.2, inv_smul_smul]
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, hg⟩ := hE n a ha
    exact mem_iUnion₂.2 ⟨_, hg, a, ⟨g, rfl⟩, rfl⟩

include R htf hfree hfin hnb in
/-- A face has infinitely many sides exactly when its stabiliser is nontrivial. -/
theorem infinite_neighbours_iff :
    {a | D.Adj n a}.Infinite ↔ ∃ g : G, g ≠ 1 ∧ g • n = n := by
  constructor
  · intro hinf
    by_contra! hc
    refine hinf ((finite_image_neighbours hfin id fun g hg a => ?_).subset (image_id _).ge)
    by_contra hne
    exact hc g (fun e => hne (by rw [e, one_smul])) hg
  · rintro ⟨g, hg, hgn⟩ hinf
    obtain ⟨a, ha⟩ := hnb
    have hn : ∀ k : ℕ, g ^ k • n = n := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_smul, hgn, ih]
    have hmem : ∀ k : ℕ, D.Adj n (g ^ k • a) := fun k =>
      (R.inner_wall_eq_zero_iff _ _).1 (by
        rw [← R.inner_eq_zero n a ha]
        conv_lhs => rw [← hn k]
        exact Wall.inner_eq_of_value_apply_eq (R.value_smul _ n) (R.value_smul _ a))
    obtain ⟨i, j, hij, e⟩ := hinf.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => g ^ k • a) hmem
    refine hg (htf g (j - i) (by omega) (hfree a ha _ (hn _) ?_))
    refine smul_left_cancel (g ^ i) ?_
    rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hij.le]
    exact e.symm

include htf hfree hcomm hfin hnb hlink in
/-- **Every face has a centre.** -/
theorem exists_isFaceCentre : ∃ w, R.IsFaceCentre n w := by
  have hbdd : ∀ w, (∀ g : G, g • n = n → lorentzMap (R.φ g) w = w) →
      ∃ M, ∀ a, D.Adj n a → lorentz (R.wall a).normalVector w ≤ M := fun w hw => by
    obtain ⟨M, hM⟩ := (finite_image_neighbours hfin
      (fun a => lorentz (R.wall a).normalVector w) fun g hg a => by
        rw [R.normalVector_smul]
        conv_lhs => rw [← hw g hg, lorentz_lorentzMap]).bddAbove
    exact ⟨M, fun a ha => hM ⟨a, ha, rfl⟩⟩
  by_cases hstab : ∃ g : G, g ≠ 1 ∧ g • n = n
  · obtain ⟨q, hq, hqn, hqa, hfix⟩ :=
      R.exists_face_point htf hfree hcomm hfin hnb hlink hstab
    refine ⟨nullLift q, ?_, ⟨nullLift_zero_pos q, (lorentz_nullLift_self q).le⟩,
      fun a ha => ?_, hbdd _ hfix, hfix, iff_of_true (lorentz_nullLift_self q) hstab⟩
    · rw [Wall.idealValue_eq_lorentz] at hqn
      linarith
    · have h := (hq a).lt_of_ne' (hqa a ha)
      rw [Wall.idealValue_eq_lorentz] at h
      linarith
  · set o := toHyperboloid R.base
    set l := lorentz (R.wall n).normalVector o
    set w := o - l • (R.wall n).normalVector
    have hfix : ∀ g : G, g • n = n → lorentzMap (R.φ g) w = w := fun g hg => by
      rw [show g = 1 from by_contra fun h => hstab ⟨g, h, hg⟩, map_one, lorentzMap_one]
    have hsq : lorentz w w = -1 - l ^ 2 := by
      simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        Wall.lorentz_normalVector_self, o, lorentz_toHyperboloid_self]
      rw [lorentz_comm (toHyperboloid R.base)]
      ring
    have hneg : lorentz w o < 0 := by
      simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, o,
        lorentz_toHyperboloid_self]
      nlinarith [sq_nonneg l]
    refine ⟨w, ?_, ⟨zero_lt_of_lorentz_neg (by nlinarith) (y := o)
      (by rw [lorentz_toHyperboloid_self]; norm_num) (toHyperboloid_zero_pos _).le hneg,
      by nlinarith⟩, fun a ha => ?_, hbdd _ hfix, hfix,
      iff_of_false (by nlinarith) hstab⟩
    · simp only [w, map_sub, map_smul, smul_eq_mul, Wall.lorentz_normalVector_self, l]
      ring
    · have h := R.value_base_pos a
      rw [Wall.value_eq_lorentz] at h
      simp only [w, map_sub, map_smul, smul_eq_mul, ← Wall.inner_eq_lorentz]
      rw [Wall.inner_comm, R.inner_eq_zero n a ha]
      linarith

variable {R} in
include htf hfree hcomm hfin hnb hlink in
/-- **An ideal point of a face is a corner or the centre.** -/
theorem IsFaceCentre.ideal_cases (hw : R.IsFaceCentre n w) {q : OnePoint ℂ}
    (hq : ∀ x, 0 ≤ (R.wall x).idealValue q) (hqn : (R.wall n).idealValue q = 0) :
    (∃ a b, D.Adj n a ∧ D.Adj n b ∧ (R.wall a).inner (R.wall b) = -1 ∧
      (R.wall a).idealValue q = 0 ∧ (R.wall b).idealValue q = 0) ∨
    ∃ c > (0 : ℝ), nullLift q = c • w := by
  rcases R.exists_square_or_fixed_of_mem_face htf hfree hcomm hq hqn with
    ⟨a, b, c, hna, -, -, hbn, -, hab, ha, hb, -⟩ | ⟨g, hg, hgn, hgq, -⟩
  · exact Or.inl ⟨a, b, hna, hbn.symm, hab, ha, hb⟩
  · obtain ⟨q', c, hc, he, -, hq'⟩ := hw.exists_point (hw.null_iff.2 ⟨g, hg, hgn⟩)
    refine Or.inr ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    rw [he, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
      R.eq_of_fixed htf hfree hcomm hfin hnb hlink hg hgn hgq (hq' g hgn)]

omit n in
/-- **Centres moved with the faces.** -/
theorem exists_equivariant_centre (hinv : CoxeterExtension.IsInvariant G D) (p : F → Prop)
    (hp : ∀ (g : G) x, p x → p (g • x)) (hex : ∀ x, p x → ∃ w, R.IsFaceCentre x w) :
    ∃ C : F → Fin 4 → ℝ, (∀ (g : G) x, C (g • x) = lorentzMap (R.φ g) (C x)) ∧
      ∀ x, p x → R.IsFaceCentre x (C x) := by
  classical
  let w : F → Fin 4 → ℝ := fun x => if h : p x then (hex x h).choose else 0
  have hw : ∀ x, p x → R.IsFaceCentre x (w x) := fun x h => by
    simp only [w, dif_pos h]
    exact (hex x h).choose_spec
  have hwfix : ∀ x (g : G), g • x = x → lorentzMap (R.φ g) (w x) = w x := fun x g hg => by
    by_cases h : p x
    · exact (hw x h).fixed g hg
    · simp only [w, dif_neg h, map_zero]
  let r : F → F := fun x => (Quotient.mk (MulAction.orbitRel G F) x).out
  have hr : ∀ x, ∃ g : G, g • r x = x := fun x => by
    have : (MulAction.orbitRel G F) (r x) x := Quotient.exact (Quotient.out_eq _)
    obtain ⟨g, hg⟩ := this
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  choose γ hγ using hr
  have hrs : ∀ (g : G) x, r (g • x) = r x := fun g x =>
    congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
  refine ⟨fun x => lorentzMap (R.φ (γ x)) (w (r x)), fun g x => ?_, fun x hx => ?_⟩
  · have h1 : γ (g • x) • r x = g • x := by rw [← hrs g x]; exact hγ (g • x)
    have hk : ((γ (g • x))⁻¹ * (g * γ x)) • r x = r x := by
      rw [mul_smul, mul_smul, hγ, inv_smul_eq_iff, h1]
    show lorentzMap _ (w (r (g • x))) = _
    rw [hrs]
    conv_lhs => rw [← hwfix _ _ hk]
    rw [← lorentzMap_mul, ← lorentzMap_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
  · have hpr : p (r x) := by
      have := hp (γ x)⁻¹ x hx
      rwa [← eq_inv_smul_iff.2 (hγ x)] at this
    have h := (hw _ hpr).smul hinv (γ x)
    rwa [hγ] at h

end Manifold3.Pattern.Realisation

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N)

/-- The stabiliser of a vertex permutes the new faces of its child. -/
theorem smul_notMem_keptFaces {x : V} (g : MulAction.stabilizer G x) {a : 𝒯.Child x}
    (ha : a ∉ 𝒯.keptFaces x) : g • a ∉ 𝒯.keptFaces x := by
  obtain ⟨n, hn⟩ := 𝒯.exists_inr_of_notMem_keptFaces ha
  rintro ⟨k, hk⟩
  change Sum.map _ _ a.1 = _ at hk
  rw [hn] at hk
  exact Sum.inr_ne_inl hk

/-- Every new face has a neighbour. -/
theorem exists_adj_newFace (n : N) : ∃ a, 𝒯.D'.Adj (.inr n) a := by
  obtain ⟨m, a, b, hm, hma, -, -⟩ := 𝒯.exists_triangle _ _ (𝒯.adj_edge n)
  obtain ⟨w⟩ := 𝒯.connected_edge _ _
    (⟨.inr n, n, rfl, rfl⟩ : {a // ∃ m, a = Sum.inr m ∧ 𝒯.edge m = _}) ⟨.inr m, m, rfl, hm⟩
  cases w with
  | nil => exact ⟨a, hma⟩
  | cons h _ => exact ⟨_, h⟩

/-- The sides of a new face are linked by corners. -/
theorem reflTransGen_isCorner {x : V} {u : 𝒯.Child x} (hu : u ∉ 𝒯.keptFaces x) {a b : 𝒯.Child x}
    (ha : (𝒯.childGraph x).Adj u a) (hb : (𝒯.childGraph x).Adj u b) :
    Relation.ReflTransGen (IsCorner (𝒯.childGraph x) u) a b := by
  obtain ⟨n, hn⟩ := 𝒯.exists_inr_of_notMem_keptFaces hu
  have ha' : 𝒯.D'.Adj u.1 a.1 := ha
  have hb' : 𝒯.D'.Adj u.1 b.1 := hb
  rw [hn] at ha' hb'
  suffices H : ∀ c, Relation.ReflTransGen (fun c d => 𝒯.D'.Adj (.inr n) c ∧ 𝒯.D'.Adj (.inr n) d ∧
      (𝒯.D'.Adj c d ∨ ∃ e, e ≠ .inr n ∧ 𝒯.D'.Adj c e ∧ 𝒯.D'.Adj d e)) a.1 c →
      ∀ d : 𝒯.Child x, d.1 = c → Relation.ReflTransGen (IsCorner (𝒯.childGraph x) u) a d from
    H _ (𝒯.connected_link n _ _ ha' hb') b rfl
  intro c hc
  induction hc with
  | refl =>
    intro d hd
    rw [Subtype.ext hd]
  | @tail c d _ hcd ih =>
    intro d' hd'
    obtain ⟨hnc, hnd, hor⟩ := hcd
    have lift : ∀ {w}, 𝒯.D'.Adj (.inr n) w → 𝒯.vertexOf w = x := fun h =>
      (𝒯.adj'_vertex h).symm.trans ((congrArg _ hn.symm).trans u.2)
    set c' : 𝒯.Child x := ⟨c, lift hnc⟩
    refine (ih c' rfl).trans ?_
    have huc : (𝒯.childGraph x).Adj u c' := by show 𝒯.D'.Adj u.1 c; rwa [hn]
    have hud : (𝒯.childGraph x).Adj u d' := by show 𝒯.D'.Adj u.1 d'.1; rwa [hn, hd']
    by_cases hcd' : (𝒯.childGraph x).Adj c' d'
    · exact .single ⟨huc, hud, Or.inl hcd'⟩
    rcases eq_or_ne c' d' with e | hne
    · rw [e]
    obtain h | ⟨e, hen, hce, hde⟩ := hor
    · exact absurd (show 𝒯.D'.Adj c d'.1 by rwa [hd']) hcd'
    have hce' : 𝒯.D'.Adj c'.1 e := hce
    set e' : 𝒯.Child x := ⟨e, (𝒯.adj'_vertex hce').symm.trans c'.2⟩
    have hdle : (𝒯.childGraph x).Adj d' e' := by show 𝒯.D'.Adj d'.1 e; rwa [hd']
    by_cases hue : (𝒯.childGraph x).Adj u e'
    · exact (Relation.ReflTransGen.single ⟨huc, hue, Or.inl (show (𝒯.childGraph x).Adj c' e' from
        hce)⟩).trans (.single ⟨hue, hud, Or.inl hdle.symm⟩)
    refine .single ⟨huc, hud, Or.inr ⟨e', huc.symm, hud, hdle, (show (𝒯.childGraph x).Adj c' e'
      from hce).symm, hne, fun h => hen ?_, hcd', hue⟩⟩
    exact ((congrArg Subtype.val h).symm.trans hn)

/-- **Centres at a vertex.** A choice of centres of the new faces, moved with them, ideal exactly
for the faces with infinitely many sides, making frames of the bent surfaces of all edges. -/
theorem exists_centres (x : V)
    (R : Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x)) :
    ∃ C : 𝒯.Child x → Fin 4 → ℝ,
      (∀ g a, C (g • a) = lorentzMap (R.φ g) (C a)) ∧
      (∀ a ∉ 𝒯.keptFaces x,
        lorentz (C a) (C a) = 0 ↔ {b | (𝒯.childGraph x).Adj a b}.Infinite) ∧
      ∀ y, Kleinian.Gluing.Pairing.IsFrame
        (R.walls.restrict (𝒯.edgeFaces x y ∪
          R.walls.orthogonalPlanes (𝒯.keptFaces x) (𝒯.edgeFaces x y)))
        (Subtype.val ⁻¹' 𝒯.edgeFaces x y) (fun i => C i.1) := by
  have htf : ∀ (g : MulAction.stabilizer G x) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1 :=
    fun g k hk h => Subtype.ext (𝒯.torsionFree g k hk (by simpa using congrArg Subtype.val h))
  have hinr : ∀ {a : 𝒯.Child x} {n : N}, a.1 = .inr n → ∀ g : MulAction.stabilizer G x,
      g • a = a → (g : G) • n = n := fun {a n} hn g h => by
    have h' : Sum.map _ _ a.1 = a.1 := congrArg Subtype.val h
    rw [hn] at h'
    exact Sum.inr_injective h'
  have hfree : ∀ a ∉ 𝒯.keptFaces x, ∀ b, (𝒯.childGraph x).Adj a b →
      ∀ g : MulAction.stabilizer G x, g • a = a → g • b = b → g = 1 := fun a ha b hab g hga hgb => by
    obtain ⟨n, hn⟩ := 𝒯.exists_inr_of_notMem_keptFaces ha
    have h : 𝒯.D'.Adj a.1 b.1 := hab
    rw [hn] at h
    exact Subtype.ext (𝒯.free_adj n b.1 g h (hinr hn g hga) (congrArg Subtype.val hgb))
  have hcomm : ∀ a ∉ 𝒯.keptFaces x, ∀ g g' : MulAction.stabilizer G x,
      g • a = a → g' • a = a → g * g' = g' * g := fun a ha g g' hg hg' => by
    obtain ⟨n, hn⟩ := 𝒯.exists_inr_of_notMem_keptFaces ha
    exact Subtype.ext (𝒯.stabiliser_comm n g g' (hinr hn g hg) (hinr hn g' hg'))
  have hnb : ∀ a ∉ 𝒯.keptFaces x, ∃ b, (𝒯.childGraph x).Adj a b := fun a ha => by
    obtain ⟨n, hn⟩ := 𝒯.exists_inr_of_notMem_keptFaces ha
    obtain ⟨b, hb⟩ := 𝒯.exists_adj_newFace n
    refine ⟨⟨b, (𝒯.adj'_vertex hb).symm.trans ((congrArg _ hn.symm).trans a.2)⟩, ?_⟩
    show 𝒯.D'.Adj a.1 b
    rwa [hn]
  have hfin := 𝒯.finite_adj_child x
  obtain ⟨C, hC, hCc⟩ := R.exists_equivariant_centre (𝒯.isInvariant_childGraph x)
    (· ∉ 𝒯.keptFaces x) (fun g a ha => 𝒯.smul_notMem_keptFaces g ha) fun a ha =>
      R.exists_isFaceCentre htf (hfree a ha) (hcomm a ha) hfin (hnb a ha)
        fun _ _ hb hc => 𝒯.reflTransGen_isCorner ha hb hc
  refine ⟨C, hC, fun a ha => (hCc a ha).null_iff.trans
    (R.infinite_neighbours_iff htf (hfree a ha) hfin (hnb a ha)).symm, fun y => ?_⟩
  set A := 𝒯.edgeFaces x y
  set T := A ∪ R.walls.orthogonalPlanes (𝒯.keptFaces x) A
  have hcl := 𝒯.isForgottenClass_edgeFaces R y
  have hmemT : ∀ {a b}, a ∈ A → (𝒯.childGraph x).Adj a b → b ∈ T := fun {a b} ha hab => by
    by_cases hb : b ∈ 𝒯.keptFaces x
    · exact Or.inr ⟨hb, a, ha, R.inner_eq_zero a b hab⟩
    · exact Or.inl (hcl.mem_of_inner a ha b hb (R.inner_eq_zero a b hab))
  have horth : ∀ {i j : T}, Kleinian.Gluing.Pairing.IsOrth (R.walls.restrict T) i j ↔
      (𝒯.childGraph x).Adj i.1 j.1 := R.inner_wall_eq_zero_iff _ _
  refine ⟨R.walls_isLocallyFinite.restrict T, fun n hn => (hCc n.1 (hcl.notMem _ hn)).eq_zero,
    fun n hn => (hCc n.1 (hcl.notMem _ hn)).future,
    fun n hn i => (hCc n.1 (hcl.notMem _ hn)).nonneg i.1,
    fun n hn a ha => (hCc n.1 (hcl.notMem _ hn)).pos a.1 (horth.1 ha),
    fun n hn h0 n' hn' hz => ?_, fun n hn => ?_, fun n hn q hq hqn => ?_⟩
  · have hc := hCc n.1 (hcl.notMem _ hn)
    obtain ⟨q, c, hc0, he, hqn, hfix⟩ := hc.exists_point h0
    obtain ⟨g, hg, hgn⟩ := hc.null_iff.1 h0
    have hq' : (R.wall n'.1).idealValue q = 0 := by
      change lorentz (R.wall n'.1).normalVector (C n.1) = 0 at hz
      rw [he, map_smul, smul_eq_mul, mul_eq_zero] at hz
      rw [Wall.idealValue_eq_lorentz, hz.resolve_left hc0.ne', mul_zero]
    obtain ⟨k, hk, hkn'⟩ := R.exists_pow_smul_eq (hfix g hgn) hq'
    by_contra hne
    obtain ⟨m, hm, hme⟩ := hn
    obtain ⟨m', hm', hme'⟩ := hn'
    refine hg (htf g k hk.ne' (Subtype.ext (𝒯.free_pair m m' _ (hme.trans hme'.symm) (fun e => hne ?_)
      (hinr hm _ ?_) (hinr hm' _ hkn'))))
    · exact Subtype.ext (Subtype.ext (by rw [hm, hm', e]))
    · clear hk hkn'
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_smul, hgn, ih]
  · obtain ⟨M, hM⟩ := (hCc n.1 (hcl.notMem _ hn)).bdd
    exact ⟨M, fun a ha => hM a.1 (horth.1 ha)⟩
  · have hnk := hcl.notMem _ hn
    have hall : ∀ b, 0 ≤ (R.wall b).idealValue q := fun b => by
      by_cases hb : b ∈ T
      · exact hq ⟨b, hb⟩
      · have hne : n.1 ≠ b := fun e => hb (e ▸ n.2)
        have h := Wall.idealValue_add_nonneg (R.inner_le n.1 b hne fun h => hb (hmemT hn h))
          (o := R.base) (add_pos (R.value_base_pos n.1) (R.value_base_pos b)) q
        change (R.wall n.1).idealValue q = 0 at hqn
        linarith
    rcases (hCc n.1 hnk).ideal_cases htf (hfree _ hnk) (hcomm _ hnk) hfin (hnb _ hnk)
        (fun _ _ hb hc => 𝒯.reflTransGen_isCorner hnk hb hc) hall hqn with
      ⟨a, b, ha, hb, hab, hqa, hqb⟩ | h
    · exact Or.inl ⟨⟨a, hmemT hn ha⟩, ⟨b, hmemT hn hb⟩, horth.2 ha, horth.2 hb, hab, hqa, hqb⟩
    · exact Or.inr h

end Manifold3.Pattern.TreeOfPieces
