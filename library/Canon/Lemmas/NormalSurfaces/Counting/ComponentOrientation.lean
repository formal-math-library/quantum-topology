/-
Orientability of a component of a surface in partially glued tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Counting.ComponentEuler
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Lemmas.NormalSurfaces.Counting.SideFlips
import Canon.Lemmas.NormalSurfaces.Surface.Orientation

/-!
# Orientability of a component

In the lifted presentation of the double, the ends of the sides of a class of pieces in the first
copy are joined at every corner: glued points of the tetrahedra follow each other across glued
faces, and each step is a corner of a polygon and a side glued inside the class.  So the union of
these polygons is orientable exactly when the class has signs, that is when it is orientable in the
sense of `OrbitCount.IsOrientableComponent`.

## Main results

* `NormalSurfaces.joinedCorners_classPolygons`: the ends at a corner are joined.
* `NormalSurfaces.nonempty_orientation_pieceUnion_iff`: the union of a class of pieces.
-/

open Set Metric Topology NormalSurface TetrahedralGluing Surface

namespace NormalSurfaces

open OrbitCount

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 10 → ℕ}
  {D : Piece n → Set (stdSimplex ℝ (Fin 4))}
  {L : Fin n → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- Gluing of points goes both ways. -/
theorem glued_symm {u v : Σ _ : Fin n, stdSimplex ℝ (Fin 4)} (h : G.Glued u v) : G.Glued v u := by
  obtain ⟨t, y⟩ := u
  obtain ⟨t', y'⟩ := v
  obtain ⟨a, f, σ, hf, hy, ht, hyy'⟩ := h
  replace ht : f.1 = t' := ht
  refine ⟨f.2, (t, a), σ⁻¹, ?_, ?_, rfl, fun c => ?_⟩
  · rw [← ht]
    exact G.pairing_symm _ _ _ hf
  · show (y' : Fin 4 → ℝ) f.2 = 0
    rw [← G.pairing_opposite _ _ _ hf, hyy']
    exact hy
  · obtain ⟨c, rfl⟩ := σ.surjective c
    simpa using (hyy' c).symm

/-- Glued points are joined by gluings. -/
theorem reflTransGen_glued_of_mk_eq {u v : Σ _ : Fin n, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk G.Glued u = Quot.mk G.Glued v) : Relation.ReflTransGen G.Glued u v := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel u v h => exact .single h
  | refl u => exact .refl
  | symm u v _ ih =>
    clear * - ih
    induction ih with
    | refl => exact .refl
    | tail _ huv ih => exact ih.head (glued_symm huv)
  | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section Corners

variable {S : Set (mirrorDouble G).space}
  {P : PolygonPresentation S ({q // q ∈ allPieces x} × Bool)}
  {φ : ({q // q ∈ allPieces x} × Bool) → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
  (hlift : PresentationLift P (fun i => (i.1.1.1, i.2)) (fun i => D i.1.1) φ face)
  (hd : ∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q))
  (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))
  (hLp : ∀ (p : Piece n) a, D p ∩ faceSet a =
    ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i)
  (hm : ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b, arcSum x (t, a) b = arcSum x f (σ b))
  (hglue : ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b i (y : stdSimplex ℝ (Fin 4)),
    i < arcSum x (t, a) b → y ∈ L t a b i → relabelPoint σ⁻¹ y ∈ L f.1 f.2 (σ b) i)

include hlift hd hL hLp hm hglue in
/-- **The ends at a corner are joined** in the polygons of a class in the first copy. -/
theorem joinedCorners_classPolygons (p : Piece n) :
    JoinedCorners P {i | i.2 = false ∧ SameComponent G x p i.1.1} := by
  set κ : Set ({q // q ∈ allPieces x} × Bool) := {i | i.2 = false ∧ SameComponent G x p i.1.1}
  let pos : P.Side × Bool → Σ _ : Fin n, stdSimplex ℝ (Fin 4) :=
    fun e => ⟨e.1.1.1.1.1, φ e.1.1 (endCentre P e)⟩
  let R : P.Side × Bool → P.Side × Bool → Prop :=
    fun c d => d = cornerSwap P c ∨ d = glueEnd P κ c
  have hcb : ∀ e : P.Side × Bool, endCentre P e ∈ closedBall (0 : ℂ) 1 := fun e => by
    simp [norm_endCentre]
  have hswap : ∀ e, pos (cornerSwap P e) = pos e := fun e => by
    simp only [pos, fst_cornerSwap, endCentre_cornerSwap]
  -- across one face
  have hstep : ∀ u v, G.Glued u v → ∀ e : P.Side × Bool, e.1.1 ∈ κ → pos e = u →
      ∃ e', Relation.ReflTransGen R e e' ∧ e'.1.1 ∈ κ ∧ pos e' = v := by
    intro u v huv e he heu
    obtain ⟨t, y⟩ := u
    obtain ⟨t', y'⟩ := v
    obtain ⟨a, f, σ, hf, hy, ht, hyy'⟩ := huv
    replace ht : f.1 = t' := ht
    -- an end at the point on a side in the face
    obtain ⟨d, hed, hda, hdpos⟩ : ∃ d : P.Side × Bool,
        Relation.ReflTransGen R e d ∧ face d.1 = a ∧ pos d = ⟨t, y⟩ := by
      obtain ⟨d, hd1, hd2, hd3⟩ : ∃ d : P.Side × Bool,
          Relation.ReflTransGen R e d ∧ d.2 = true ∧ pos d = ⟨t, y⟩ := by
        obtain ⟨s, _ | _⟩ := e
        · refine ⟨_, .single (Or.inl rfl), ?_, (hswap _).trans heu⟩
          simp [cornerSwap]
        · exact ⟨_, .refl, rfl, heu⟩
      obtain ⟨s, b⟩ := d
      obtain rfl : b = true := hd2
      have hz : (φ s.1 (endCentre P (s, true)) : Fin 4 → ℝ) a = 0 := by
        have hpy : φ s.1 (endCentre P (s, true)) = y := eq_of_heq (Sigma.mk.inj hd3).2
        rw [hpy]
        exact hy
      have hc : endCentre P (s, true) = rim (P.sides s.1) (s.2 + 1) := by
        simp [endCentre, turnParam]
      rw [hc, hlift.corner] at hz
      rcases hz with h | h
      · exact ⟨_, hd1, h.symm, hd3⟩
      · exact ⟨cornerSwap P (s, true), hd1.tail (Or.inl rfl), h.symm, (hswap _).trans hd3⟩
    have hdκ : d.1.1 ∈ κ := by
      clear hdpos hda
      induction hed with
      | refl => exact he
      | tail _ hcd ih =>
        rcases hcd with rfl | rfl
        · rw [fst_cornerSwap]; exact ih
        · exact fst_glueEnd_mem ih
    obtain ⟨s, b⟩ := d
    obtain ⟨rfl, hφy⟩ := Sigma.mk.inj hdpos
    replace hφy := eq_of_heq hφy
    have hsf : G.pairing (s.1.1.1.1, face s) = some (f, σ) := by rw [hda]; exact hf
    have : NeZero (P.sides s.1) := ⟨sides_ne_zero P _⟩
    obtain ⟨hcopy, i, hs, -⟩ := sideFlips_spec hlift hL hLp hm hglue s hsf
    have hpk : (P.partner s).1 ∈ κ :=
      ⟨hcopy.trans hdκ.1, .trans _ _ _ hdκ.2 (.rel _ _ ⟨_, _, i, hs⟩)⟩
    have hpf := hlift.partner_face s
    simp only [mirrorDouble, mirrorPair_of_some G hsf, Prod.mk.injEq] at hpf
    have hv : (mirrorDouble G).vertexMap ((s.1.1.1.1, s.1.2), face s) = σ := by
      simp [mirrorDouble, mirrorPair_of_some G hsf]
    refine ⟨glueEnd P κ (s, b), hed.tail (Or.inr rfl), fst_glueEnd_mem hdκ, ?_⟩
    rw [glueEnd_of_mem hpk]
    have hrel := hlift.partner_point s (turnParam b 0)
      (turnParam_mem_Icc.2 (left_mem_Icc.2 zero_le_one))
    rw [hv, turnParam_turnParam] at hrel
    have hy' : relabelPoint σ⁻¹ y = y' := by
      ext c
      obtain ⟨c, rfl⟩ := σ.surjective c
      simpa using (hyy' c).symm
    refine Sigma.ext (hpf.1.1.trans ht) (heq_of_eq ?_)
    rw [← hy', ← hφy]
    simp only [pos, endCentre]
    rw [Bool.xor_comm b]
    exact hrel
  intro e e' he he' hee'
  have hpoint : ∀ d : P.Side × Bool, d.1.1 ∈ κ →
      foldMap G ((endPoint P d 0 : S) : (mirrorDouble G).space) = Quot.mk G.Glued (pos d) :=
          fun d _ => by
    rw [endPoint_zero, hlift.map_eq _ _ (hcb d), foldMap_mk]
  have heq : Quot.mk G.Glued (pos e) = Quot.mk G.Glued (pos e') := by
    rw [← hpoint e he, ← hpoint e' he', hee']
  have hchain := reflTransGen_glued_of_mk_eq heq
  obtain ⟨d, hed, hdκ, hdpos⟩ : ∃ d, Relation.ReflTransGen R e d ∧ d.1.1 ∈ κ ∧ pos d = pos e' := by
    generalize pos e' = v at hchain
    induction hchain with
    | refl => exact ⟨e, .refl, he, rfl⟩
    | tail _ huv ih =>
      obtain ⟨d, hed, hdκ, rfl⟩ := ih
      obtain ⟨d', hdd', hd'κ, hd'⟩ := hstep _ _ huv d hdκ rfl
      exact ⟨d', hed.trans hdd', hd'κ, hd'⟩
  obtain ⟨ht, hy⟩ := Sigma.mk.inj hdpos
  replace hy := eq_of_heq hy
  have hi : e'.1.1 = d.1.1 := by
    refine Prod.ext (Subtype.ext (by_contra fun hne => ?_)) (he'.1.trans hdκ.1.symm)
    exact Set.disjoint_left.1 (hd _ _ ht (Ne.symm hne))
      (hlift.image_eq d.1.1 ▸ mem_image_of_mem _ (hcb d))
      (hy ▸ hlift.image_eq e'.1.1 ▸ mem_image_of_mem _ (hcb e'))
  rw [hi] at hy
  rcases eq_or_eq_cornerSwap hi (hlift.injOn _ (hcb e') (hcb d) hy.symm) with rfl | rfl
  · exact hed
  · exact hed.tail (Or.inl rfl)

end Corners

variable {S : Set G.space}
  (h : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
    (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
      {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p)
  (hd : ∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q))
  (hU : ∀ t y, Quot.mk G.Glued ⟨t, y⟩ ∈ S ↔ ∃ p : Piece n, p.1 = t ∧ y ∈ D p)
  (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))
  (hLp : ∀ (p : Piece n) a, D p ∩ faceSet a =
    ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i)
  (hglue : ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b i (y : stdSimplex ℝ (Fin 4)),
    i < arcSum x (t, a) b → y ∈ L t a b i → relabelPoint σ⁻¹ y ∈ L f.1 f.2 (σ b) i)
  (hD : ∀ p ∈ allPieces x, IsPieceOfType p.2.1 (D p))
  (hemp : ∀ p ∉ allPieces x, D p = ∅)

include h hd hU hL hLp hglue hD hemp in
/-- **Orientability of the union of a class of pieces.** -/
theorem nonempty_orientation_pieceUnion_iff (p : Piece n) :
    Nonempty (TopManifold.Orientation 2 (pieceUnion G x D p)) ↔ IsOrientableComponent G x p := by
  classical
  have := (mirrorDouble G).t2Space_space
  have hm : ∀ t a f σ, G.pairing (t, a) = some (f, σ) →
      ∀ b, arcSum x (t, a) b = arcSum x f (σ b) := fun t a f σ hf b => by
    have := arcSum_eq_of_hasPieceCoordinates (mirrorDouble G)
      (hasPieceCoordinates_foldMap_preimage G h) ((t, false), a) b
    simpa [mirrorDouble, mirrorPair_of_some G hf, arcSum_mirrorCoordinates] using this
  obtain ⟨P, φ, face, hlift⟩ := exists_classLift hd hU hD hemp
  obtain ⟨hhomeo⟩ := nonempty_homeomorph_carrier hlift p
  rw [nonempty_orientation_congr hhomeo,
    nonempty_orientation_carrier_iff (joinedCorners_classPolygons hlift hd hL hLp hm hglue p)]
  exact exists_signs_iff_isOrientableComponent hlift hd hL hLp hm hglue p

end NormalSurfaces
