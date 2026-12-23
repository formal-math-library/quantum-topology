/-
A normal surface of a listed manifold is carried to the flat surface of its numbers.
-/
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.Isotopy
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.JoinList
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutSurface
import Canon.Manifold3.Hierarchy.Proofs.First.DoubleGluing
import Canon.Manifold3.Hierarchy.Proofs.Recorded
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation

/-!
# Flat surfaces from normal surfaces

The discs of a normal surface in the tetrahedra of a listed manifold give numbers that agree on
common edges, as they count the points of the surface there.  In the double of the manifold the
pulled back surface and the flat surface have the same coordinates, so a normal isotopy carries
one to the other, and it keeps either copy.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_flat_of_normal`.
-/

open Set Function Topology Manifold3
open NormalSurface NormalSurfaces.Retriangulate TetrahedralGluing

namespace NormalSurfaces.Haken.Hierarchy

/-- An elementary disc, read in the coordinates of its corners, separates their two sides. -/
theorem isDiscSeparating_of_isElementaryDisc {M : Type*} [TopologicalSpace M]
    {T : Canon.Triangulation M} {τ : Type} {σ : τ → Fin 4 → Fin T.numVertices}
    (hσ : ∀ t, Injective (σ t)) {t : τ} {D : T.NormalDiscType}
    (hs : Finset.univ.image (σ t) = D.tetrahedron) {P : Finset (Fin 4)}
    (hP : P.image (σ t) = D.part) {E : Set (Fin T.numVertices → ℝ)}
    (hE : T.IsElementaryDisc D E) :
    IsDiscSeparating P {z : stdSimplex ℝ (Fin 4) | placeMap σ t z ∈ E} := by
  classical
  obtain ⟨h, hface, rfl⟩ := hE
  have hmem : ∀ z : stdSimplex ℝ (Fin 4),
      placeMap σ t z ∈ Canon.closedSimplex D.tetrahedron := fun z =>
    ⟨placeMap_mem_stdSimplex t hσ z, fun v hv => placeMap_apply_of_notMem t _ fun b e =>
      hv (hs ▸ Finset.mem_image.2 ⟨b, Finset.mem_univ b, e⟩)⟩
  let F : stdSimplex ℝ (Fin 4) ≃ Canon.closedSimplex D.tetrahedron :=
    { toFun := fun z => ⟨placeMap σ t z, hmem z⟩
      invFun := fun x => ⟨fun b => x.1 (σ t b), fun b => x.2.1.1 _, by
        rw [← Finset.sum_image (f := x.1) fun a _ b _ e => hσ t e, hs,
          Finset.sum_subset (Finset.subset_univ _) fun v _ hv => x.2.2 v hv]
        exact x.2.1.2⟩
      left_inv := fun z => Subtype.ext (funext fun b => placeMap_apply_label hσ t z b)
      right_inv := fun x => Subtype.ext (funext fun v => by
        by_cases hv : ∃ b, σ t b = v
        · obtain ⟨b, rfl⟩ := hv
          exact placeMap_apply_label hσ t _ b
        · push Not at hv
          exact (placeMap_apply_of_notMem t _ hv).trans (x.2.2 v fun h => by
            obtain ⟨b, -, e⟩ := Finset.mem_image.1 (hs ▸ h)
            exact hv b e).symm) }
  let e := Continuous.homeoOfEquivCompactToT2 (f := F)
    (((placeMap σ t).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  have hzero : ∀ (z : stdSimplex ℝ (Fin 4)) a, (z : Fin 4 → ℝ) a = 0 ↔
      (e z).1 ∈ Canon.closedSimplex (D.tetrahedron.erase (σ t a)) := fun z a => by
    refine ⟨fun h0 => ⟨(hmem z).1, fun v hv => ?_⟩, fun hz => ?_⟩
    · by_cases hv' : v ∈ D.tetrahedron
      · obtain rfl : v = σ t a := by simpa [hv'] using hv
        exact (placeMap_apply_label hσ t _ a).trans h0
      · exact (hmem z).2 v hv'
    · exact (placeMap_apply_label hσ t (z : Fin 4 → ℝ) a).symm.trans
        (hz.2 _ (Finset.notMem_erase _ _))
  let φ := e.trans (h.trans e.symm)
  have hφ : ∀ z, e (φ z) = h (e z) := fun z => e.apply_symm_apply _
  refine ⟨φ, fun b => if b ∈ P then -1 else 1, fun z a => ?_, fun b hb => by simp [hb],
    fun b hb => by simp [hb], ?_⟩
  · rw [hzero, hzero, hφ]
    exact hface _ (Finset.erase_subset _ _) _
  have hval : ∀ z : stdSimplex ℝ (Fin 4),
      affineValue (fun b => if b ∈ P then -1 else 1) z = 0 ↔
        ∑ v ∈ D.part, (e z).1 v = 1 / 2 := fun z => by
    rw [← hP, Finset.sum_image fun a _ b _ e => hσ t e,
      Finset.sum_congr rfl fun b _ => show (e z).1 (σ t b) = (z : Fin 4 → ℝ) b from
        placeMap_apply_label hσ t _ b]
    have hpt : ∀ b, (if b ∈ P then (-1 : ℝ) else 1) * (z : Fin 4 → ℝ) b =
        (z : Fin 4 → ℝ) b - 2 * if b ∈ P then (z : Fin 4 → ℝ) b else 0 := fun b => by
      split_ifs <;> ring
    simp only [affineValue, hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, coord_sum,
      Finset.sum_ite_mem, Finset.univ_inter]
    constructor <;> intro <;> linarith
  ext z
  constructor
  · rintro ⟨x, hx, hxz⟩
    refine ⟨e.symm x, (hval _).2 (by rw [e.apply_symm_apply]; exact hx), e.injective ?_⟩
    rw [hφ, e.apply_symm_apply]
    exact Subtype.ext hxz
  · rintro ⟨w, hw, rfl⟩
    exact ⟨e w, (hval w).1 hw, (congrArg Subtype.val (hφ w)).symm⟩

variable {d : ℕ × List (List ℕ)}

/-- **A normal surface of a list meets the tetrahedra in pieces**, numbered by its
coordinates. -/
theorem exists_pieces_of_normal (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)} (hmono : ∀ t, StrictMono (V t))
    (hmem : ∀ t, ∃ l ∈ d.2, ∀ v, v ∈ range (V t) ↔ (v : ℕ) ∈ l)
    {D : Set (tetrahedraSpace d)} {v : (listTriangulation d).NormalDiscType → ℕ}
    (hD : (listTriangulation d).IsNormalSurfaceWithCoordinates D v) :
    ∃ y : Fin (tetraList d).length × Fin 10 → ℕ, (∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0) ∧
      ∀ t, ∃ P : (Σ k : Fin 10, Fin (y (t, k))) → Set (stdSimplex ℝ (Fin 4)),
        (∀ p, IsPieceOfType p.1 (P p)) ∧ Pairwise (fun p q => Disjoint (P p) (P q)) ∧
          {z : stdSimplex ℝ (Fin 4) |
            ∃ hz : placeMap V t z ∈ tetrahedraSpace d, ⟨_, hz⟩ ∈ D} = ⋃ p, P p := by
  classical
  have hnum : ∀ t b, ∃ i, labelAt (d := d) i = V t b := fun t b =>
    let ⟨_, hl, h⟩ := hmem t
    exists_labelAt_eq hl ((h _).1 ⟨b, rfl⟩)
  choose σ hσ using hnum
  have hσm : ∀ t, StrictMono (σ t) := fun t a b hab =>
    strictMono_labelAt.lt_iff_lt.1 (by rw [hσ, hσ]; exact hmono t hab)
  let F : Fin (tetraList d).length → Finset (Fin (usedLabels d).length) :=
    fun t => Finset.univ.image (σ t)
  have hF4 : ∀ t, (F t).card = 4 := fun t => by
    simp [F, Finset.card_image_of_injective _ (hσm t).injective]
  have hF3 : ∀ t, F t ∈ (listTriangulation d).simplicesOfDim 3 := fun t => by
    obtain ⟨l, hl, h⟩ := hmem t
    refine (mem_tets_listTriangulation hd).2 ⟨l, hl, Finset.ext fun i => ?_⟩
    simp only [memberNumbers, Finset.mem_filter, Finset.mem_univ, true_and, F, Finset.mem_image,
      ← h, mem_range]
    exact exists_congr fun b => by rw [← hσ, strictMono_labelAt.injective.eq_iff]
  have hcut : ∀ t k, discCut (F t) k = (separatedCorners k).image (σ t) := fun t k => by
    rw [discCut_eq_map (hF4 t), filter_cutRanks, Finset.map_eq_image]
    exact congrArg (fun f => (separatedCorners k).image f)
      (Finset.orderEmbOfFin_unique (hF4 t)
        (fun b => Finset.mem_image_of_mem _ (Finset.mem_univ b)) (hσm t)).symm
  let type : Fin (tetraList d).length → Fin 7 → (listTriangulation d).NormalDiscType := fun t k =>
    ⟨(F t, discCut (F t) k), hF3 t, discCut_subset _ _, discCut_card_cases (hF4 t) k⟩
  let y : Fin (tetraList d).length × Fin 10 → ℕ := fun q =>
    if h : q.2.val < 7 then v (type q.1 ⟨q.2, h⟩) else 0
  refine ⟨y, fun t k hk => dif_neg (not_lt.2 hk), fun t => ?_⟩
  obtain ⟨E, hE, hdisj, hU⟩ := hD.exists_discs (F t) (hF3 t)
  have hlt : ∀ p : Σ k : Fin 10, Fin (y (t, k)), p.1.val < 7 := fun p => by
    by_contra h
    have h0 : y (t, p.1) = 0 := dif_neg h
    exact absurd p.2.isLt (by omega)
  let idx : (Σ k : Fin 10, Fin (y (t, k))) →
      Σ u : {u : (listTriangulation d).NormalDiscType // u.tetrahedron = F t}, Fin (v u.1) :=
    fun p => ⟨⟨type t ⟨p.1, hlt p⟩, rfl⟩, Fin.cast (dif_pos (hlt p)) p.2⟩
  have hinj : Injective idx := by
    rintro ⟨k, i⟩ ⟨k', i'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    have hk := discCut_injective (hF4 t) (congrArg (fun u => u.1.part) h1)
    obtain rfl : k = k' := Fin.ext (Fin.mk.inj_iff.1 hk)
    exact congrArg (Sigma.mk k) (Fin.cast_injective _ (eq_of_heq h2))
  have hsurj : Surjective idx := by
    rintro ⟨⟨u, hu⟩, i⟩
    obtain ⟨k, hk⟩ := exists_discCut_eq (hF4 t) (hu ▸ u.2.2.1 : u.part ⊆ F t)
      (by rw [← hu]; exact u.2.2.2)
    obtain rfl : u = type t k := Subtype.ext (Prod.ext hu hk.symm)
    have hy : y (t, k.castLE (by norm_num)) = v (type t k) := dif_pos k.isLt
    exact ⟨⟨k.castLE (by norm_num), Fin.cast hy.symm i⟩, rfl⟩
  refine ⟨fun p => {z : stdSimplex ℝ (Fin 4) | placeMap σ t z ∈ E (idx p)}, fun p => ?_,
    fun p q hpq => ?_, ?_⟩
  · rw [show p.1 = (⟨p.1, hlt p⟩ : Fin 7).castLE (by norm_num) from Fin.ext rfl,
      isPieceOfType_disc]
    exact isDiscSeparating_of_isElementaryDisc (fun t => (hσm t).injective) rfl
      (hcut t _).symm (hE (idx p))
  · exact disjoint_left.2 fun z hp hq => disjoint_left.1 (hdisj (hinj.ne hpq)) hp hq
  ext z
  simp only [mem_iUnion, mem_ofPred_eq]
  rw [← hsurj.exists (p := fun i => placeMap σ t z ∈ E i), ← mem_iUnion, hU]
  have hspread : spreadWeights (placeMap σ t (z : Fin 4 → ℝ)) = placeMap V t z := funext fun w => by
    by_cases hw : ∃ b, V t b = w
    · obtain ⟨b, rfl⟩ := hw
      rw [← hσ, spreadWeights_labelAt, placeMap_apply_label fun t => (hσm t).injective, hσ,
        placeMap_apply_label fun t => (hmono t).injective]
    · push Not at hw
      rw [placeMap_apply_of_notMem t _ hw]
      exact Finset.sum_eq_zero fun i hi => placeMap_apply_of_notMem t _ fun b e =>
        hw b (by rw [← hσ, e]; exact (Finset.mem_filter.1 hi).2)
  have hclosed : placeMap σ t z ∈ Canon.closedSimplex (F t) :=
    ⟨placeMap_mem_stdSimplex t (fun t => (hσm t).injective) z, fun w hw =>
      placeMap_apply_of_notMem t _ fun b e => hw (Finset.mem_image.2 ⟨b, Finset.mem_univ b, e⟩)⟩
  constructor
  · rintro ⟨hz, hzD⟩
    have hK : placeMap σ t z ∈ Canon.geometricRealization (usedComplex d) :=
      mem_biUnion (Finset.mem_filter.1 (hF3 t)).2.1 hclosed
    refine ⟨⟨⟨_, hK⟩, ?_, rfl⟩, hclosed⟩
    show (listTriangulation d).homeo ⟨_, hK⟩ ∈ D
    rwa [show (listTriangulation d).homeo ⟨_, hK⟩ = ⟨_, hz⟩ from Subtype.ext hspread]
  · rintro ⟨⟨x, hx, hxz⟩, -⟩
    have e : ((listTriangulation d).homeo x : Fin (d.1 + 1) → ℝ) = placeMap V t z := by
      rw [← hspread, ← hxz]
      rfl
    exact ⟨e ▸ ((listTriangulation d).homeo x).2, Set.mem_of_eq_of_mem (Subtype.ext e.symm) hx⟩

/-- The points of a set on an edge are those of its part in a tetrahedron there. -/
theorem encard_edgePoints {τ : Type} {V : τ → Fin 4 → Fin (d.1 + 1)} (hV : ∀ t, Injective (V t))
    (D : Set (tetrahedraSpace d)) (t : τ) (b c : Fin 4) :
    {x : Fin (d.1 + 1) → ℝ | ∃ hx : x ∈ tetrahedraSpace d,
      ⟨x, hx⟩ ∈ D ∧ ∀ w, w ≠ V t b → w ≠ V t c → x w = 0}.encard =
    ({z : stdSimplex ℝ (Fin 4) | ∃ hz : placeMap V t z ∈ tetrahedraSpace d, ⟨_, hz⟩ ∈ D} ∩
      edgeOf b c).encard := by
  classical
  rw [← (((placeMap_injective hV t).comp Subtype.val_injective).injOn).encard_image]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, hxD, hout⟩
    have hne : ∀ w, w ∉ range (V t) → x w = 0 := fun w hw =>
      hout w (fun e => hw ⟨b, e.symm⟩) fun e => hw ⟨c, e.symm⟩
    obtain ⟨hx0, hx1⟩ := (mem_space_iff_support.1 hx).1
    let z : stdSimplex ℝ (Fin 4) := ⟨fun i => x (V t i), fun i => hx0 _, by
      rw [← Finset.sum_image (f := x) fun a _ b _ e => hV t e,
        Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hne w fun ⟨i, hi⟩ =>
          hw (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)]
      exact hx1⟩
    have hxz : placeMap V t z = x := funext fun w => by
      by_cases hw : w ∈ range (V t)
      · obtain ⟨i, rfl⟩ := hw
        exact placeMap_apply_label hV t _ i
      · rw [hne w hw, placeMap_apply_of_notMem t _ fun i e => hw ⟨i, e⟩]
    exact ⟨z, ⟨⟨hxz ▸ hx, Set.mem_of_eq_of_mem (Subtype.ext hxz) hxD⟩,
      fun i hib hic => hout _ ((hV t).ne hib) ((hV t).ne hic)⟩, hxz⟩
  · rintro ⟨z, ⟨⟨hz, hzD⟩, hze⟩, rfl⟩
    refine ⟨hz, hzD, fun w hwb hwc => ?_⟩
    by_cases hw : ∃ i, V t i = w
    · obtain ⟨i, rfl⟩ := hw
      exact (placeMap_apply_label hV t (z : Fin 4 → ℝ) i).trans
        (hze i (fun e => hwb (e ▸ rfl)) fun e => hwc (e ▸ rfl))
    · push Not at hw
      exact placeMap_apply_of_notMem t _ hw

/-- A map of a double that keeps the tetrahedra keeps a copy. -/
theorem exists_mk_of_keeps {m : ℕ}
    {g : TetrahedralGluing (Fin (m + m))} {k : Bool} {f : g.space ≃ₜ g.space}
    (hf : ∀ t F, f '' g.simplexSet t F = g.simplexSet t F) {p : g.space}
    (hp : ∃ t z, p = Quot.mk g.Glued ⟨sideCopy k t, z⟩) :
    ∃ t z, f p = Quot.mk g.Glued ⟨sideCopy k t, z⟩ := by
  obtain ⟨t, z, rfl⟩ := hp
  have h := mem_image_of_mem f (show Quot.mk g.Glued ⟨sideCopy k t, z⟩ ∈
    g.simplexSet (sideCopy k t) Finset.univ from
      ⟨z, fun i hi => absurd (Finset.mem_univ i) hi, rfl⟩)
  rw [hf] at h
  obtain ⟨z', -, hz'⟩ := h
  exact ⟨t, z', hz'.symm⟩

/-- The numbers of the pieces of a set of a double are labelled numbers, as they count the
points of the set on the edges. -/
theorem isLabelledNumbers_of_pieces {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ t, Injective (V t)) (hrange : ∀ t u, range (V t) = range (V u) → t = u)
    {y : Fin (tetraList d).length × Fin 10 → ℕ}
    (hoct : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0) {D : Set (tetrahedraSpace d)}
    {g : TetrahedralGluing (Fin ((tetraList d).length + (tetraList d).length))} {S : Set g.space}
    (hS : g.HasPieceCoordinates S fun p => y ((sideOf p.1).2, p.2))
    (hZ : ∀ t, g.tetrahedronPart (sideCopy false t) S =
      {z : stdSimplex ℝ (Fin 4) | ∃ hz : placeMap V t z ∈ tetrahedraSpace d, ⟨_, hz⟩ ∈ D}) :
    IsLabelledNumbers V y := by
  classical
  let y₂ : Fin ((tetraList d).length + (tetraList d).length) × Fin 10 → ℕ :=
    fun p => y ((sideOf p.1).2, p.2)
  have hcompat : IsCompatible y₂ := hS.isCompatible g fun w => by simp [hoct]
  have hnum : IsDiscNumbers y :=
    ⟨fun t => by simpa [y₂] using hcompat (sideCopy false t), hoct⟩
  -- the numbers count the points on the edges
  have hcount : ∀ t b c, b ≠ c → ({x : Fin (d.1 + 1) → ℝ | ∃ hx : x ∈ tetrahedraSpace d,
      ⟨x, hx⟩ ∈ D ∧ ∀ w, w ≠ V t b → w ≠ V t c → x w = 0}).encard + 1 =
        (edgeGaps y t b c : ℕ∞) := by
    intro t b c hbc
    obtain ⟨a, hab, hac⟩ := (by decide : ∀ b c : Fin 4, ∃ a, a ≠ b ∧ a ≠ c) b c
    rw [edgeGaps_eq_arcSum hbc hab hac, Nat.cast_add, Nat.cast_one]
    congr 1
    rw [show arcSum y (t, a) b + arcSum y (t, a) c = arcSum y₂ (sideCopy false t, a) b +
      arcSum y₂ (sideCopy false t, a) c by simp [arcSum, y₂],
      ← g.encard_tetrahedronPart_inter_edgeOf hS (sideCopy false t) hab hac hbc, hZ,
      encard_edgePoints hV]
  exact ⟨hnum, hV, hrange, fun t t' b c b' c' hb hc => by
    rcases eq_or_ne b c with rfl | hbc
    · obtain rfl : b' = c' := hV t' (hb.symm.trans hc)
      simp [edgeGaps_self]
    · have hbc' : b' ≠ c' := fun e => hbc (hV t (hb.trans (e ▸ hc.symm)))
      have h1 := hcount t b c hbc
      rw [hb, hc, hcount t' b' c' hbc'] at h1
      exact_mod_cast h1.symm⟩

/-- A homeomorphism above a retraction that keeps the image of its section descends. -/
theorem exists_homeomorph_of_retraction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (fold : C(Y, X)) (sec : C(X, Y)) (hsec : ∀ x, fold (sec x) = x) (f : Y ≃ₜ Y)
    (h : ∀ x, sec (fold (f (sec x))) = f (sec x))
    (h' : ∀ x, sec (fold (f.symm (sec x))) = f.symm (sec x)) :
    ∃ φ : X ≃ₜ X, ∀ x, φ x = fold (f (sec x)) :=
  ⟨{ toFun := fun x => fold (f (sec x))
     invFun := fun x => fold (f.symm (sec x))
     left_inv := fun x => by simp [h, hsec]
     right_inv := fun x => by simp [h', hsec]
     continuous_toFun := fold.continuous.comp (f.continuous.comp sec.continuous)
     continuous_invFun := fold.continuous.comp (f.symm.continuous.comp sec.continuous) },
    fun _ => rfl⟩

/-- **A normal surface is carried to the flat surface of its numbers.** -/
theorem exists_flat_of_normal (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d)) {D : Set (tetrahedraSpace d)}
    {v : (listTriangulation d).NormalDiscType → ℕ}
    (hD : (listTriangulation d).IsNormalSurfaceWithCoordinates D v) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ) (φ : tetrahedraSpace d ≃ₜ tetrahedraSpace d),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧
      Subtype.val '' (φ '' D) = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) ''
        flatBand y t {0} := by
  classical
  obtain ⟨V, hlab, hV, hrange, hmem, hspace⟩ := exists_memberLabels hd
  obtain ⟨y, hoct, hpieces⟩ :=
    exists_pieces_of_normal hd (strictMono_of_cornerLabel hd hlab) hmem hD
  have hsp : (tetraSpan V).space = tetrahedraSpace d := by
    ext x
    rw [space_tetraSetComplex, mem_iUnion, hspace]
    refine exists_congr fun t => ?_
    rw [← image_placeMap_eq_closedFace hV, image_univ]
    rfl
  let u : (tetraSpan V).space ≃ₜ tetrahedraSpace d := Homeomorph.setCongr hsp
  have hM : TopManifold.IsTopologicalManifold 3 (tetraSpan V).space :=
    (TopManifold.IsTopologicalManifold.ofOther hX.1).of_homeomorph u.symm
  have hset : Injective (tetraSet V) := fun t t' h => hrange t t' (by
    simpa [tetraSet] using congrArg (fun s : Finset _ => (s : Set (Fin (d.1 + 1)))) h)
  obtain ⟨g, hg, hsame, -, -⟩ := exists_doublePairing hV (degree_triangle hV hset hM).1
  obtain ⟨fold, sec, hfold, hsecfold, hsec, -⟩ := exists_fold_sections hV hset hM hg hsame
  let q : Bool → Fin (tetraList d).length → stdSimplex ℝ (Fin 4) → g.space := fun k t z =>
    Quot.mk g.Glued ⟨sideCopy k t, z⟩
  set S : Set g.space := (fun p => u (fold p)) ⁻¹' D
  let y₂ : Fin ((tetraList d).length + (tetraList d).length) × Fin 10 → ℕ :=
    fun p => y ((sideOf p.1).2, p.2)
  have hZ : ∀ k t, g.tetrahedronPart (sideCopy k t) S =
      {z : stdSimplex ℝ (Fin 4) | ∃ hz : placeMap V t z ∈ tetrahedraSpace d, ⟨_, hz⟩ ∈ D} :=
    fun k t => Set.ext fun z => by
      have e : (u (fold (q k t z)) : Fin (d.1 + 1) → ℝ) = placeMap V t z := hfold k t z
      refine ⟨fun (h : u (fold (q k t z)) ∈ D) => ⟨e ▸ (u (fold (q k t z))).2, ?_⟩,
        fun ⟨hz, h⟩ => show u (fold (q k t z)) ∈ D from ?_⟩
      · exact Set.mem_of_eq_of_mem (Subtype.ext e.symm) h
      · exact Set.mem_of_eq_of_mem (Subtype.ext e) h
  have hS : g.HasPieceCoordinates S y₂ := by
    intro w
    obtain ⟨k, t, rfl⟩ : ∃ k t, sideCopy k t = w := ⟨_, _, sideCopy_sideOf w⟩
    rw [hZ]
    have key : ∀ t', t' = t → ∃ P : (Σ i : Fin 10, Fin (y (t', i))) → Set (stdSimplex ℝ (Fin 4)),
        (∀ p, IsPieceOfType p.1 (P p)) ∧ Pairwise (fun p p' => Disjoint (P p) (P p')) ∧
          {z : stdSimplex ℝ (Fin 4) |
            ∃ hz : placeMap V t z ∈ tetrahedraSpace d, ⟨_, hz⟩ ∈ D} = ⋃ p, P p :=
      fun t' e => by subst e; exact hpieces _
    exact key _ (congrArg Prod.snd (sideOf_sideCopy k t))
  have hy : IsLabelledNumbers V y :=
    isLabelledNumbers_of_pieces hV hrange hoct hS (hZ false)
  have hy₂ : IsFlatCoordinates g y₂ :=
    hy.isFlatCoordinates_fold (π := fun w => (sideOf w).2) fun f b hb => (hg f.1 f.2).2 b hb
  obtain ⟨H, -, -, himg, hsimp⟩ :=
    hS.isNormallyIsotopic (hasPieceCoordinates_flatSurface hy₂)
  have hrep : ∀ x, ∃ t z, sec false x = q false t z := fun x => by
    obtain ⟨t, z, hz⟩ := (hspace _).1 (u x).2
    refine ⟨t, z, ?_⟩
    rw [show x = fold (q false t z) from Subtype.ext (hz.symm.trans (hfold false t z).symm)]
    exact hsecfold false t z
  have hkeep : ∀ f : g.space ≃ₜ g.space,
      (∀ t F, f '' g.simplexSet t F = g.simplexSet t F) → ∀ x,
        ∃ t z, f (sec false x) = q false t z := fun f hf x => exists_mk_of_keeps hf (hrep x)
  have hback : ∀ f : g.space ≃ₜ g.space,
      (∀ t F, f '' g.simplexSet t F = g.simplexSet t F) → ∀ x,
        sec false (fold (f (sec false x))) = f (sec false x) := fun f hf x => by
    obtain ⟨t, z, hx⟩ := hkeep f hf x
    rw [hx]
    exact hsecfold false t z
  have hsymm : ∀ t F, (H 1).symm '' g.simplexSet t F = g.simplexSet t F := fun t F => by
    conv_lhs => rw [← hsimp 1 t F]
    exact (H 1).symm_image_image _
  obtain ⟨φ₀, hφ₀⟩ := exists_homeomorph_of_retraction fold (sec false) (hsec false) (H 1)
    (hback (H 1) (hsimp 1)) (hback (H 1).symm hsymm)
  let φ : tetrahedraSpace d ≃ₜ tetrahedraSpace d := u.symm.trans (φ₀.trans u)
  have hφ : ∀ x, φ x = u (fold (H 1 (sec false (u.symm x)))) := fun x =>
    congrArg u (hφ₀ (u.symm x))
  have hband : ∀ t, flatBand y₂ (sideCopy false t) {0} = flatBand y t {0} := fun t => by
    ext z
    simp [flatBand, discLevel, cornerLevel, squareLevel, edgeGaps, edgeCount, arcSum, y₂]
  refine ⟨V, y, φ, hlab, hy, ?_⟩
  ext p
  simp only [mem_iUnion, image_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxS : sec false (u.symm x) ∈ S := by
      show u (fold (sec false (u.symm x))) ∈ D
      rwa [hsec, u.apply_symm_apply]
    obtain ⟨t, z, hz⟩ := hkeep (H 1) (hsimp 1) (u.symm x)
    refine ⟨t, z, ?_, ?_⟩
    · rw [← hband, ← hy₂.tetrahedronPart_flatSurface]
      show q false t z ∈ flatSurface y₂ g
      rw [← hz, ← himg]
      exact mem_image_of_mem _ hxS
    · show placeMap V t z = (φ x : Fin (d.1 + 1) → ℝ)
      rw [hφ]
      rw [hz]
      exact (hfold false t z).symm
  · rintro ⟨t, z, hz, rfl⟩
    rw [← hband, ← hy₂.tetrahedronPart_flatSurface] at hz
    obtain ⟨s, hs, hsq⟩ := himg.symm ▸ (show q false t z ∈ flatSurface y₂ g from hz)
    have hs' : sec false (fold s) = s := by
      have h := hback (H 1).symm hsymm (fold (q false t z))
      rwa [hsecfold, show Quot.mk g.Glued ⟨sideCopy false t, z⟩ = H 1 s from hsq.symm,
        Homeomorph.symm_apply_apply] at h
    refine ⟨u (fold s), hs, ?_⟩
    show (φ (u (fold s)) : Fin (d.1 + 1) → ℝ) = _
    rw [hφ]
    rw [u.symm_apply_apply, hs', hsq]
    exact hfold false t z

end NormalSurfaces.Haken.Hierarchy
