/-
Functions of lifted tetrahedra that do not change across faces.
-/
import Canon.Lemmas.Ptolemy.Frames
import Canon.Ptolemy.Decoration
import Mathlib.Topology.Subpath

/-!
# Lifted tetrahedra are joined across faces

Map the complement of the vertices of an ordered gluing of finitely many tetrahedra into a space
in which small paths with the same endpoints are homotopic, so that every class of paths between
image points comes from the complement. Then a function of lifted tetrahedra (a tetrahedron and a
class of paths to its barycentre) that does not change across any face is constant.

Route: follow a path; near each point a representative star is joined to that point by segments.

## Main results

* `TetrahedralGluing.crossing_eq`: the crossing path as two segments.
* `TetrahedralGluing.eq_of_crossing_invariant`: such a function is constant.
-/

noncomputable section

open Set Topology
open scoped unitInterval

universe u v

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ)

lemma continuous_coord (i : Fin 4) : Continuous fun z : IdealPoint τ => z.coord i := by
  have h : Continuous fun z : Σ _ : τ, stdSimplex ℝ (Fin 4) => (z.2 : Fin 4 → ℝ) i :=
    continuous_sigma fun _ => (continuous_apply i).comp continuous_subtype_val
  exact h.comp continuous_subtype_val

/-- Two paths of one tetrahedron with the same ends are homotopic. -/
lemma homotopic_of_same_tetrahedron {x y : IdealPoint τ} (γ γ' : Path x y)
    (h : ∀ s, (γ s).1.1 = x.1.1) (h' : ∀ s, (γ' s).1.1 = x.1.1) : γ.Homotopic γ' := by
  refine ⟨{ toFun := fun p => segment (γ p.2) (γ' p.2) ((h _).trans (h' _).symm) p.1,
            continuous_toFun := ?_, map_zero_left := fun s => by simp, map_one_left := fun s => by simp,
            prop' := ?_ }⟩
  · let F : I × I → stdSimplex ℝ (Fin 4) := fun p =>
      (segment (γ p.2) (γ' p.2) ((h _).trans (h' _).symm) p.1).1.2
    have hF : Continuous F := Continuous.subtype_mk (continuous_pi fun i =>
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_coord i).comp (γ.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_coord i).comp (γ'.continuous.comp continuous_snd)))) _
    have hval : Continuous fun p : I × I => (⟨x.1.1, F p⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
      continuous_sigmaMk.comp hF
    refine (hval.subtype_mk (p := fun z => ∀ i, (z.2 : Fin 4 → ℝ) i ≠ 1) fun p =>
      (segment (γ p.2) (γ' p.2) ((h _).trans (h' _).symm) p.1).2).congr fun p => ?_
    exact IdealPoint.ext (h p.2).symm rfl
  · intro s p hp
    rcases hp with rfl | rfl
    · refine IdealPoint.ext rfl (funext fun i => ?_)
      show (1 - (s : ℝ)) * (γ 0).coord i + (s : ℝ) * (γ' 0).coord i = (γ 0).coord i
      rw [γ.source, γ'.source]; ring
    · refine IdealPoint.ext rfl (funext fun i => ?_)
      show (1 - (s : ℝ)) * (γ 1).coord i + (s : ℝ) * (γ' 1).coord i = (γ 1).coord i
      rw [γ.target, γ'.target]; ring

/-- The barycentre of a tetrahedron as one of its points. -/
def centrePoint (t : τ) : IdealPoint τ :=
  ⟨⟨t, simplexCentre⟩, fun _ => show (1 : ℝ) / 4 ≠ 1 by norm_num⟩

/-- The centre of a face as one of the points of its tetrahedron. -/
def facePoint (f : τ × Fin 4) : IdealPoint τ :=
  ⟨⟨f.1, towardsFace f.2 1⟩, towardsFace_ne_one _ _⟩

/-- The image of a segment in the complement of the vertices. -/
def segmentPath (x y : IdealPoint τ) (h : x.1.1 = y.1.1) : Path (g.idealMk x) (g.idealMk y) :=
  (segment x y h).map g.continuous_idealMk

lemma segmentPath_trans {x y w : IdealPoint τ} (h : x.1.1 = y.1.1) (h' : y.1.1 = w.1.1) :
    ((g.segmentPath x y h).trans (g.segmentPath y w h')).Homotopic
      (g.segmentPath x w (h.trans h')) := by
  rw [segmentPath, segmentPath, ← Path.map_trans]
  refine Path.Homotopic.map (homotopic_of_same_tetrahedron _ _ (fun s => ?_) fun s => rfl)
    ⟨g.idealMk, g.continuous_idealMk⟩
  rw [Path.trans_apply]
  split_ifs
  · rfl
  · exact h.symm

lemma toFaceCentre_eq (f : τ × Fin 4) :
    g.toFaceCentre f = g.segmentPath (centrePoint f.1) (facePoint f) rfl := by
  refine Path.ext (funext fun s => ?_)
  show g.idealMk ⟨⟨f.1, towardsFace f.2 s⟩, towardsFace_ne_one _ _⟩ =
    g.idealMk (segment (centrePoint f.1) (facePoint f) rfl s)
  refine congrArg g.idealMk (IdealPoint.ext rfl (funext fun i => ?_))
  show (1 - (s : ℝ)) / 4 + (if i = f.2 then (0 : ℝ) else (s : ℝ) / 3) =
    (1 - (s : ℝ)) * (1 / 4) + (s : ℝ) * ((1 - ((1 : I) : ℝ)) / 4 +
      if i = f.2 then (0 : ℝ) else ((1 : I) : ℝ) / 3)
  rw [show ((1 : I) : ℝ) = 1 from rfl]
  split_ifs <;> ring

/-- The crossing path is the segment to the centre of the face followed by the segment from it. -/
lemma crossing_eq (f : τ × Fin 4) : g.crossing f =
    (g.segmentPath (centrePoint f.1) (facePoint f) rfl).trans
      ((g.segmentPath (facePoint (g.partner f)) (centrePoint (g.partner f).1) rfl).cast
        (g.faceCentre_eq f) rfl) := by
  rw [crossing, toFaceCentre_eq, toFaceCentre_eq]
  congr 1
  refine Path.ext (funext fun s => ?_)
  refine congrArg g.idealMk (IdealPoint.ext rfl (funext fun i => ?_))
  show (1 - ((unitInterval.symm s : I) : ℝ)) * (centrePoint (g.partner f).1).coord i +
      ((unitInterval.symm s : I) : ℝ) * (facePoint (g.partner f)).coord i =
    (1 - (s : ℝ)) * (facePoint (g.partner f)).coord i +
      (s : ℝ) * (centrePoint (g.partner f).1).coord i
  rw [unitInterval.coe_symm_eq]
  ring

/-- Two steps of a segment through the centre of a face. -/
lemma segmentPath_crossing {z z' : IdealPoint τ} {f : τ × Fin 4} (hz : z.1.1 = f.1)
    (hz' : z'.1.1 = (g.partner f).1) (hf : z.coord f.2 = 0)
    (hc : ∀ c, z'.coord (g.vertexMap f c) = z.coord c) (e : g.idealMk z' = g.idealMk z) :
    ((g.segmentPath z' (centrePoint (g.partner f).1) hz').cast e.symm rfl).Homotopic
      ((g.segmentPath z (centrePoint f.1) hz).trans (g.crossing f)) := by
  have hface : g.segmentPath z (facePoint f) hz =
      (g.segmentPath z' (facePoint (g.partner f)) hz').cast e.symm (g.faceCentre_eq f) := by
    refine Path.ext (funext fun s => Subtype.ext (Quot.sound ⟨f.2, ?_, ?_, fun c => ?_⟩))
    · show (1 - (s : ℝ)) * z.coord f.2 + (s : ℝ) * ((1 - ((1 : I) : ℝ)) / 4 +
        if f.2 = f.2 then (0 : ℝ) else ((1 : I) : ℝ) / 3) = 0
      simp [hf]
    · show (g.partner (z.1.1, f.2)).1 = z'.1.1
      rw [hz, hz']
    · show (1 - (s : ℝ)) * z'.coord (g.vertexMap (z.1.1, f.2) c) + (s : ℝ) * ((1 - ((1 : I) : ℝ)) / 4 +
          if g.vertexMap (z.1.1, f.2) c = (g.partner f).2 then (0 : ℝ) else ((1 : I) : ℝ) / 3) =
        (1 - (s : ℝ)) * z.coord c + (s : ℝ) * ((1 - ((1 : I) : ℝ)) / 4 +
          if c = f.2 then (0 : ℝ) else ((1 : I) : ℝ) / 3)
      rw [hz, show ((f.1, f.2) : τ × Fin 4) = f from rfl, hc, ← g.vertexMap_self]
      simp only [EmbeddingLike.apply_eq_iff_eq]
  rw [crossing_eq]
  have h1 := g.segmentPath_trans (x := z) (y := centrePoint f.1) (w := facePoint f) hz rfl
  have h2 := (g.segmentPath_trans (x := z') (y := facePoint (g.partner f))
    (w := centrePoint (g.partner f).1) hz' rfl).pathCast e.symm rfl
  refine Path.Homotopic.trans ?_ ⟨Path.Homotopy.transAssoc _ _ _⟩
  refine Path.Homotopic.trans ?_ (Path.Homotopic.hcomp h1.symm (Path.Homotopic.refl _))
  refine h2.symm.trans ?_
  rw [hface]
  exact Path.Homotopic.refl _

lemma exists_close_subset {x : IdealPoint τ} {O : Set (IdealPoint τ)} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ r > 0, ∀ w, Close r w x → w ∈ O := by
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hO
  have hc : Continuous fun w : stdSimplex ℝ (Fin 4) =>
      (⟨x.1.1, w⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) := @continuous_sigmaMk τ (fun _ => stdSimplex ℝ (Fin 4)) _ x.1.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) x.1.2 hx
  refine ⟨r, hr, fun w hw => ?_⟩
  have : w.1.2 ∈ Metric.ball x.1.2 r := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hr]
    exact hw.2
  have h := hball this
  obtain ⟨⟨t, y⟩, hy⟩ := w
  obtain rfl : t = x.1.1 := hw.1
  exact h

/-- The trivial frames. -/
def trivialFrames (hord : g.IsOrdered) : g.FrameSystem PUnit.{1} PUnit.{1} :=
  { frame := fun _ _ => PUnit.unit, isOrdered := hord,
    exists_match := fun _ => ⟨1, fun _ _ => rfl⟩, free := fun _ _ _ _ _ _ _ => rfl }

variable [Finite τ]

lemma finite_fibre (hord : g.IsOrdered) (z : IdealPoint τ) :
    {x | g.idealMk x = g.idealMk z}.Finite := by
  have : Fintype τ := Fintype.ofFinite τ
  refine (Set.finite_range fun p : τ × Equiv.Perm (Fin 4) => (p.1, fun i => z.coord (p.2 i))).preimage
    (f := fun x : IdealPoint τ => (x.1.1, x.coord)) ?_ |>.subset fun x hx => ?_
  · exact fun x _ y _ h => IdealPoint.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · obtain ⟨m, hm⟩ := (g.trivialFrames hord).exists_match_of_eq (z := x) (z' := z) hx
    obtain ⟨φ, hφ⟩ := hm.carries
    exact ⟨(x.1.1, φ), Prod.ext rfl (funext fun i => hφ.1 i)⟩

lemma quotient_cast_trans {Z : Type*} [TopologicalSpace Z] {x y y' w : Z}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y' w) (e : y' = y) :
    (a.cast rfl e).trans b = a.trans (b.cast e.symm rfl) := by
  subst e
  simp

variable {Y : Type u} [TopologicalSpace Y] {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y}

/-- A function of lifted tetrahedra that does not change across the faces is constant. -/
theorem eq_of_crossing_invariant (hord : g.IsOrdered)
    (hloc : ∀ y : Y, ∃ B ∈ 𝓝 y, ∀ (a : Y) (γ : Path a a), range γ ⊆ B → γ.Homotopic (Path.refl a))
    (hsurj : ∀ (p q : ↥(g.idealVerticesᶜ)) (η : Path.Homotopic.Quotient (ι p) (ι q)),
      ∃ γ : Path p q, Path.Homotopic.Quotient.mk (γ.map ι.continuous) = η)
    {A : Type*} (a : ∀ t : τ, Path.Homotopic.Quotient y₀ (ι (g.centre t)) → A)
    (ha : ∀ (f : τ × Fin 4) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre f.1))),
      a (g.partner f).1 (ξ.trans (Path.Homotopic.Quotient.mk ((g.crossing f).map ι.continuous))) =
        a f.1 ξ) (t t' : τ) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t)))
    (ξ' : Path.Homotopic.Quotient y₀ (ι (g.centre t'))) : a t ξ = a t' ξ' := by
  let cls : ∀ {p q : ↥(g.idealVerticesᶜ)}, Path p q → Path.Homotopic.Quotient (ι p) (ι q) :=
    fun γ => Path.Homotopic.Quotient.mk (γ.map ι.continuous)
  have cls_trans : ∀ {p q r : ↥(g.idealVerticesᶜ)} (γ : Path p q) (γ' : Path q r),
      cls (γ.trans γ') = (cls γ).trans (cls γ') := fun γ γ' => by
    simp only [cls, Path.map_trans, Path.Homotopic.Quotient.mk_trans]
  have cls_eq : ∀ {p q : ↥(g.idealVerticesᶜ)} {γ γ' : Path p q}, γ.Homotopic γ' →
      cls γ = cls γ' := fun h => Path.Homotopic.Quotient.eq.2 (h.map ι)
  let Az : ∀ z : IdealPoint τ, Path.Homotopic.Quotient y₀ (ι (g.idealMk z)) → A := fun z η =>
    a z.1.1 (η.trans (cls (g.segmentPath z (centrePoint z.1.1) rfl)))
  have hR : ∀ {z z'} (e : g.idealMk z' = g.idealMk z) (η : Path.Homotopic.Quotient y₀
      (ι (g.idealMk z))), Az z' (η.cast rfl (congrArg ι e)) = Az z η := by
    intro z z' e
    refine (g.idealMk_induction (R := fun z z' => ∃ e : g.idealMk z' = g.idealMk z,
      ∀ η : Path.Homotopic.Quotient y₀ (ι (g.idealMk z)),
        Az z' (η.cast rfl (congrArg ι e)) = Az z η)
      (fun z => ⟨rfl, fun η => by rw [Path.Homotopic.Quotient.cast_rfl_rfl]⟩)
      ?_ ?_ ?_ e.symm).elim fun _ h => h
    · rintro z z' ⟨e, h⟩
      refine ⟨e.symm, fun η => ?_⟩
      have := h (η.cast rfl (congrArg ι e.symm))
      rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] at this
      exact this.symm
    · rintro z z' z'' ⟨e, h⟩ ⟨e', h'⟩
      refine ⟨e'.trans e, fun η => ?_⟩
      rw [← h η, ← h' (η.cast rfl (congrArg ι e)), Path.Homotopic.Quotient.cast_cast]
    · intro z z' h
      refine ⟨(Subtype.ext (Quot.sound h)).symm, fun η => ?_⟩
      have e : g.idealMk z' = g.idealMk z := (Subtype.ext (Quot.sound h)).symm
      show Az z' (η.cast rfl (congrArg ι e)) = Az z η
      obtain ⟨i, hi, ht, hc⟩ := h
      obtain ⟨⟨t₁, x₁⟩, hx₁⟩ := z'
      obtain rfl : (g.partner (z.1.1, i)).1 = t₁ := ht
      show a _ _ = a _ _
      rw [← ha (z.1.1, i), Path.Homotopic.Quotient.trans_assoc]
      congr 1
      have key := cls_eq (g.segmentPath_crossing (z := z) (f := (z.1.1, i))
        (z' := ⟨⟨_, x₁⟩, hx₁⟩) rfl rfl hi hc e)
      replace key := key.trans (cls_trans _ _)
      show (η.cast rfl (congrArg ι e)).trans _ = η.trans ((cls _).trans (cls (g.crossing _)))
      refine Eq.trans ?_ (congrArg (fun w => η.trans w) key)
      exact quotient_cast_trans η _ (congrArg ι e)
  -- the value at a point of the complement
  let rep : ↥(g.idealVerticesᶜ) → IdealPoint τ := fun p => (g.idealMk_surjective p).choose
  let B' : ∀ p, Path.Homotopic.Quotient y₀ (ι p) → A := fun p η =>
    Az (rep p) (η.cast rfl (congrArg ι (g.idealMk_surjective p).choose_spec))
  have hB' : ∀ z η, B' (g.idealMk z) η = Az z η := fun z η =>
    hR (g.idealMk_surjective (g.idealMk z)).choose_spec η
  have hB'cast : ∀ {p q} (e : q = p) (η : Path.Homotopic.Quotient y₀ (ι p)),
      B' q (η.cast rfl (congrArg ι e)) = B' p η := by
    rintro p q rfl η; rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  have hpath : ∀ {p q} (γ : Path p q) (η : Path.Homotopic.Quotient y₀ (ι p)),
      B' q (η.trans (cls γ)) = B' p η := by
    intro p q γ η
    have hsub : ∀ η₀ : Path.Homotopic.Quotient y₀ (ι (γ 0)),
        IsLocallyConstant fun u => B' (γ u) (η₀.trans (cls (γ.subpath 0 u))) := by
      intro η₀
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun u₀ => ?_
      obtain ⟨z₀, hz₀⟩ := g.idealMk_surjective (γ u₀)
      obtain ⟨B, hB, hBhom⟩ := hloc (ι (γ u₀))
      obtain ⟨O, hOB, hO, hO₀⟩ := mem_nhds_iff.1 hB
      have hfin := g.finite_fibre hord z₀
      obtain ⟨δ₀, hδ₀⟩ := exists_gap z₀.coord
      have hr : ∀ x : IdealPoint τ, ∃ r > 0,
          g.idealMk x = g.idealMk z₀ → ∀ w, Close r w x → ι (g.idealMk w) ∈ O := by
        intro x
        by_cases hx : g.idealMk x = g.idealMk z₀
        · obtain ⟨r, hr, h⟩ := exists_close_subset (x := x)
            ((hO.preimage ι.continuous).preimage g.continuous_idealMk)
            (show ι (g.idealMk x) ∈ O by rw [hx, hz₀]; exact hO₀)
          exact ⟨r, hr, fun _ => h⟩
        · exact ⟨1, one_pos, fun h => absurd h hx⟩
      choose r hr0 hr using hr
      classical
      let D : Finset ℝ := insert δ₀ (hfin.toFinset.image r)
      have hD : D.Nonempty := Finset.insert_nonempty _ _
      set δ := D.min' hD
      have hδpos : 0 < δ := by
        obtain h | h := Finset.mem_insert.1 (D.min'_mem hD)
        · exact lt_of_lt_of_eq hδ₀.1 h.symm
        · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
          exact lt_of_lt_of_eq (hr0 x) hx
      have hδ : Gap δ z₀.coord := hδ₀.mono hδpos (D.min'_le _ (Finset.mem_insert_self _ _))
      have hW : {s | γ s ∈ FrameSystem.nearSet δ z₀ ∧ ι (γ s) ∈ O} ∈ 𝓝 u₀ :=
        Filter.inter_mem (γ.continuous.continuousAt.preimage_mem_nhds
          (((g.trivialFrames hord).isOpen_nearSet hδ).mem_nhds
            ⟨z₀, z₀, hz₀, rfl, close_self hδpos _⟩))
        ((ι.continuous.comp γ.continuous).continuousAt.preimage_mem_nhds (hO.mem_nhds hO₀))
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hW
      filter_upwards [Metric.ball_mem_nhds u₀ hρ] with u hu
      have hrange : ∀ w, ι (γ.subpath u₀ u w) ∈ O := by
        intro w
        have hw : γ.subpath u₀ u w ∈ γ '' uIcc u₀ u := by
          rw [← Path.range_subpath]; exact mem_range_self w
        obtain ⟨s, hs, hs'⟩ := hw
        rw [← hs']
        refine (hball ?_).2
        have := abs_sub_left_of_mem_uIcc (a := (u₀ : ℝ)) (b := (u : ℝ)) (c := (s : ℝ)) hs
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hu
        exact lt_of_le_of_lt this hu
      obtain ⟨y, x', hy, hx', hclose⟩ := (hball hu).1
      -- the two ends in one star
      have key : ∀ (c : Path (g.idealMk x') (g.idealMk y)), (∀ w, ι (c w) ∈ O) →
          ∀ η₁, Az y (η₁.trans (cls c)) = Az x' η₁ := by
        intro c hcO η₁
        show a _ _ = a _ _
        have hseg : ∀ w, ι (g.segmentPath y x' hclose.1 w) ∈ O := fun w => by
          refine hr x' hx' _ ⟨hclose.1, fun i => ?_⟩
          have h1 := hclose.2 i
          have h2 : r x' ≥ δ := D.min'_le _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem r (hfin.mem_toFinset.2 hx')))
          have hw := w.2.1
          have hw' := w.2.2
          rw [segment_coord, show (1 - (w : ℝ)) * y.coord i + (w : ℝ) * x'.coord i - x'.coord i =
            (1 - (w : ℝ)) * (y.coord i - x'.coord i) by ring, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ 1 - w by linarith)]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
            (lt_of_lt_of_le h1 h2)
        have hloop : cls (c.trans (g.segmentPath y x' hclose.1)) =
            Path.Homotopic.Quotient.refl _ := by
          refine Path.Homotopic.Quotient.eq.2 (hBhom _ _ ?_)
          rintro _ ⟨w, rfl⟩
          show ι ((c.trans (g.segmentPath y x' hclose.1)) w) ∈ B
          refine hOB ?_
          rw [Path.trans_apply]
          split_ifs
          · exact hcO _
          · exact hseg _
        have aux : ∀ (t₁ : τ) (e : x'.1.1 = t₁),
            a t₁ ((η₁.trans (cls c)).trans
              (cls (g.segmentPath y (centrePoint t₁) (hclose.1.trans e)))) =
            a x'.1.1 (η₁.trans (cls (g.segmentPath x' (centrePoint x'.1.1) rfl))) := by
          rintro _ rfl
          rw [cls_trans] at hloop
          have e1 := (cls_eq (g.segmentPath_trans hclose.1
            (w := centrePoint x'.1.1) rfl)).symm.trans (cls_trans _ _)
          refine congrArg (a x'.1.1) (Eq.trans (Path.Homotopic.Quotient.trans_assoc _ _ _) ?_)
          refine congrArg (fun w => η₁.trans w) ((congrArg (fun w => (cls c).trans w) e1).trans ?_)
          refine (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans ?_
          exact (congrArg (fun w => Path.Homotopic.Quotient.trans w
            (cls (g.segmentPath x' (centrePoint x'.1.1) rfl))) hloop).trans
              (Path.Homotopic.Quotient.refl_trans _)
        exact aux y.1.1 hclose.1.symm
      have key' : ∀ {p₀ q₀ : ↥(g.idealVerticesᶜ)} (ep : g.idealMk x' = p₀)
          (eq' : g.idealMk y = q₀) (c : Path p₀ q₀), (∀ w, ι (c w) ∈ O) →
          ∀ η₁, B' q₀ (η₁.trans (cls c)) = B' p₀ η₁ := by
        rintro _ _ rfl rfl c hc η₁
        rw [hB', hB', key c hc η₁]
      rw [← key' (hx'.trans hz₀) hy (γ.subpath u₀ u) hrange, Path.Homotopic.Quotient.trans_assoc,
        ← cls_trans, cls_eq ⟨Path.Homotopy.subpathTransSubpath γ 0 u₀ u⟩]
    have h := (hsub (η.cast rfl (congrArg ι γ.source))).apply_eq_of_preconnectedSpace 1 0
    rw [Path.subpath_zero_one, Path.subpath_self] at h
    have e1 : (η.cast rfl (congrArg ι γ.source)).trans (cls (γ.cast γ.source γ.target)) =
        (η.trans (cls γ)).cast rfl (congrArg ι γ.target) := by
      induction η using Path.Homotopic.Quotient.ind with | mk η => ?_
      simp only [cls, ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
      refine congrArg _ (Path.ext (funext fun s => ?_))
      simp [Path.trans_apply]
    have e0 : (η.cast rfl (congrArg ι γ.source)).trans (cls (Path.refl (γ 0))) =
        η.cast rfl (congrArg ι γ.source) := by
      rw [show cls (Path.refl (γ 0)) = Path.Homotopic.Quotient.refl _ from congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))]
      exact Path.Homotopic.Quotient.trans_refl _
    rw [e1, e0, hB'cast γ.target, hB'cast γ.source] at h
    exact h
  have hcentre : ∀ (t : τ) (η : Path.Homotopic.Quotient y₀ (ι (g.centre t))),
      B' (g.centre t) η = a t η := fun t η => by
    refine (hB' (centrePoint t) η).trans ?_
    show a _ (η.trans _) = _
    congr 1
    have : cls (g.segmentPath (centrePoint t) (centrePoint t) rfl) =
        Path.Homotopic.Quotient.refl _ := by
      refine Path.Homotopic.Quotient.eq.2 ?_
      rw [show (g.segmentPath (centrePoint t) (centrePoint t) rfl) = Path.refl _ from
        Path.ext (funext fun s => congrArg g.idealMk
          (IdealPoint.ext rfl (funext fun i => by
            show (1 - (s : ℝ)) * (centrePoint t).coord i + (s : ℝ) * (centrePoint t).coord i = _
            rw [← add_mul, sub_add_cancel, one_mul])))]
      exact (Path.ext (funext fun _ => rfl) : (Path.refl (g.idealMk (centrePoint t))).map ι.continuous =
        Path.refl _) ▸ Path.Homotopic.refl _
    exact (congrArg (fun w => η.trans w) this).trans (Path.Homotopic.Quotient.trans_refl _)
  obtain ⟨γ, hγ⟩ := hsurj _ _ (ξ.symm.trans ξ')
  rw [← hcentre t ξ, ← hcentre t' ξ', ← hpath γ ξ]
  congr 1
  rw [show cls γ = _ from hγ, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end TetrahedralGluing

end
