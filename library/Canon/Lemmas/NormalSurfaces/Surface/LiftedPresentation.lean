/-
Presentations of surfaces made of pieces, with the polygons lifted to the tetrahedra.
-/
import Canon.Lemmas.NormalSurface.Gluing.SurfacePolygons

/-!
# Lifted presentations

A set which meets every tetrahedron of a gluing in disjoint pieces is presented by these pieces as
polygons whose sides are glued linearly.  The presentation remembers for each polygon the map into
its tetrahedron and for each side its face: the partner of a side lies in the partner face, and
its lift is the lift of the side relabelled by the gluing.

## Main results

* `NormalSurfaces.PresentationLift`: the lifts of a presentation.
* `NormalSurfaces.exists_presentationLift`: surfaces made of pieces have lifted presentations.
-/

open Set Metric NormalSurface TetrahedralGluing Surface

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {ι : Type}

/-- The polygons of a presentation are lifted by `h` to the pieces `D` in the tetrahedra `tet`,
the sides to the faces named by `face`. -/
structure PresentationLift (P : PolygonPresentation S ι) (tet : ι → τ)
    (D : ι → Set (stdSimplex ℝ (Fin 4))) (h : ι → ℂ → stdSimplex ℝ (Fin 4))
    (face : P.Side → Fin 4) : Prop where
  /-- The lifts are continuous. -/
  continuousOn : ∀ i, ContinuousOn (h i) (closedBall 0 1)
  /-- The lifts are injective. -/
  injOn : ∀ i, InjOn (h i) (closedBall 0 1)
  /-- A lift is onto its piece. -/
  image_eq : ∀ i, h i '' closedBall 0 1 = D i
  /-- The open polygon is inside the tetrahedron. -/
  interior : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ a, (h i z : Fin 4 → ℝ) a ≠ 0
  /-- An open side is in its open face. -/
  side : ∀ s : P.Side, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a,
    (h s.1 (rim (P.sides s.1) (s.2 + t)) : Fin 4 → ℝ) a = 0 ↔ a = face s
  /-- A corner is on the edge of the faces of its two sides. -/
  corner : ∀ (s : P.Side) a,
    (h s.1 (rim (P.sides s.1) (s.2 + 1)) : Fin 4 → ℝ) a = 0 ↔ a = face s ∨ a = face (P.next s)
  /-- Neighbouring sides are in different faces. -/
  face_ne : ∀ s, face s ≠ face (P.next s)
  /-- The presentation is the lift followed by the projection to the glued space. -/
  map_eq : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1,
    (P.map i z : g.space) = Quot.mk g.Glued ⟨tet i, h i z⟩
  /-- The partner of a side is in the partner face. -/
  partner_face : ∀ s : P.Side,
    (tet (P.partner s).1, face (P.partner s)) = g.partner (tet s.1, face s)
  /-- Glued sides have lifts that the gluing exchanges. -/
  partner_point : ∀ s : P.Side, ∀ t ∈ Icc (0 : ℝ) 1,
    h (P.partner s).1
        (rim (P.sides (P.partner s).1) ((P.partner s).2 + turnParam (P.flipped s) t)) =
      relabelPoint (g.vertexMap (tet s.1, face s))⁻¹ (h s.1 (rim (P.sides s.1) (s.2 + t)))

/-- A continuous injective map of the unit interval onto itself either fixes or exchanges the
ends. -/
theorem exists_turn_strictMonoOn {u : ℝ → ℝ} (hc : ContinuousOn u (Icc (0 : ℝ) 1))
    (hi : InjOn u (Icc (0 : ℝ) 1)) (hm : MapsTo u (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hs : SurjOn u (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) :
    ∃ b : Bool, StrictMonoOn (fun t => u (turnParam b t)) (Icc (0 : ℝ) 1) ∧
      u (turnParam b 0) = 0 ∧ u (turnParam b 1) = 1 := by
  obtain ⟨x, hx, hx0⟩ := hs (left_mem_Icc.2 zero_le_one)
  obtain ⟨y, hy, hy1⟩ := hs (right_mem_Icc.2 zero_le_one)
  have h0 := hm (left_mem_Icc.2 zero_le_one)
  have h1 := hm (right_mem_Icc.2 zero_le_one)
  rcases hc.strictMonoOn_of_injOn_Icc' zero_le_one hi with hmono | hanti
  · refine ⟨false, ?_, ?_, ?_⟩
    · simpa [turnParam] using hmono
    · simp only [turnParam, Bool.false_eq_true, if_false]
      exact le_antisymm ((hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1).trans hx0.le) h0.1
    · simp only [turnParam, Bool.false_eq_true, if_false]
      exact le_antisymm h1.2 (hy1.ge.trans (hmono.monotoneOn hy (right_mem_Icc.2 zero_le_one) hy.2))
  · refine ⟨true, fun s hs' t ht hst => ?_, ?_, ?_⟩
    · exact hanti (turnParam_mem_Icc.2 ht) (turnParam_mem_Icc.2 hs')
        (by simp only [turnParam, if_true]; linarith)
    · simp only [turnParam, if_true, sub_zero]
      exact le_antisymm ((hanti.antitoneOn hx (right_mem_Icc.2 zero_le_one) hx.2).trans hx0.le) h1.1
    · simp only [turnParam, if_true, sub_self]
      exact le_antisymm h0.2 (hy1.ge.trans (hanti.antitoneOn (left_mem_Icc.2 zero_le_one) hy hy.1))

/-- A point in an open face and the point with the same image in the partner face. -/
theorem relabelPoint_eq_zero_iff (g : TetrahedralGluing τ) {t : τ} {a : Fin 4}
    {x : stdSimplex ℝ (Fin 4)} (hx : ∀ c, (x : Fin 4 → ℝ) c = 0 ↔ c = a) (c : Fin 4) :
    (relabelPoint (g.vertexMap (t, a))⁻¹ x : Fin 4 → ℝ) c = 0 ↔ c = (g.partner (t, a)).2 := by
  rw [← g.vertexMap_self (t, a)]
  simp [hx, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

/-- An open arc inside a closed arc has its closure inside it. -/
theorem exists_eq_of_Ioo {Z : Type*} [TopologicalSpace Z] [T2Space Z] {p q : ℝ → Z}
    (hq : Continuous q) (hp : Continuous p)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1, q v = p t) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, q v = p t := by
  have hsub : p '' Icc (0 : ℝ) 1 ⊆ q '' Icc (0 : ℝ) 1 := by
    rw [← closure_Ioo zero_ne_one]
    refine (image_closure_subset_closure_image hp).trans (closure_minimal ?_ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨v, hv, e⟩ := h t ht
      exact ⟨v, subset_closure hv, e⟩
    · rw [closure_Ioo zero_ne_one]
      exact (isCompact_Icc.image hq).isClosed
  exact fun t ht => hsub ⟨t, ht, rfl⟩

/-- A coordinate that vanishes on an open side of a lift vanishes on the closed side. -/
theorem lift_side_eq_zero {k : ℂ → stdSimplex ℝ (Fin 4)} (hk : ContinuousOn k (closedBall 0 1))
    {n : ℕ} {r : ℝ} {a : Fin 4}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, (k (rim n (r + t)) : Fin 4 → ℝ) a = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (k (rim n (r + t)) : Fin 4 → ℝ) a = 0 := by
  have hcl : IsClosed {t' : ℝ | (k (rim n (r + t')) : Fin 4 → ℝ) a = 0} :=
    isClosed_eq ((continuous_apply _).comp (continuous_subtype_val.comp
      (hk.comp_continuous ((continuous_rim _).comp (by fun_prop))
        fun _ => rim_mem_closedBall _ _))) continuous_const
  exact hcl.closure_subset_iff.2 h (by rwa [closure_Ioo zero_ne_one])

section Sides

variable {tet : ι → τ} {kind : ι → Fin 10} {D : ι → Set (stdSimplex ℝ (Fin 4))}
  {h : ι → ℂ → stdSimplex ℝ (Fin 4)} {face : ∀ i, Fin (pieceSides (kind i)) → Fin 4}
  (hP : ∀ i, IsPolygonPiece (D i) (h i) (face i))
include hP

/-- The lift of a closed side is injective. -/
theorem injOn_lift_side (s : Σ i, Fin (pieceSides (kind i))) :
    InjOn (fun u => h s.1 (rim (pieceSides (kind s.1)) ((s.2 : ℕ) + u))) (Icc (0 : ℝ) 1) := by
  intro a ha b hb e
  have hr := (hP s.1).injOn (rim_mem_closedBall _ _) (rim_mem_closedBall _ _) e
  have hn : (2 : ℝ) ≤ (pieceSides (kind s.1) : ℕ) := by
    exact_mod_cast (by decide : ∀ k, 2 ≤ pieceSides k) _
  obtain ⟨m, hm⟩ := (rim_eq_rim_iff (NeZero.ne _)).1 hr
  rcases lt_trichotomy m 0 with h0 | h0 | h0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    nlinarith [ha.1, hb.2]
  · subst h0
    simpa using hm
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
    nlinarith [ha.2, hb.1]

/-- The lift of a side is continuous. -/
theorem continuous_lift_side (s : Σ i, Fin (pieceSides (kind i))) :
    Continuous fun u => h s.1 (rim (pieceSides (kind s.1)) ((s.2 : ℕ) + u)) :=
  (hP s.1).continuousOn.comp_continuous
    ((continuous_rim _).comp (by fun_prop)) fun _ => rim_mem_closedBall _ _

/-- Pieces in one tetrahedron have lifts apart. -/
theorem eq_of_lift_eq (hdisj : ∀ i j, i ≠ j → tet i = tet j → Disjoint (D i) (D j)) {i j : ι}
    {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1)
    (et : tet j = tet i) (e : h j w = h i z) : j = i ∧ w = z := by
  have hmem : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, h i z ∈ D i := fun i z hz =>
    (hP i).image_eq ▸ mem_image_of_mem _ hz
  obtain rfl : j = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj j i hne et) (hmem j w hw) (e ▸ hmem i z hz)
  exact ⟨rfl, (hP j).injOn hw hz e⟩

variable [Finite τ] [Finite ι]

/-- **Each side has a partner in the partner face**, onto which the gluing maps it. -/
theorem exists_partnerSide (hdisj : ∀ i j, i ≠ j → tet i = tet j → Disjoint (D i) (D j))
    (hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔ ∃ i, tet i = t ∧ y ∈ D i) :
    ∃ partner : (Σ i, Fin (pieceSides (kind i))) → (Σ i, Fin (pieceSides (kind i))),
      (∀ s, (tet (partner s).1, face _ (partner s).2) = g.partner (tet s.1, face s.1 s.2)) ∧
      (∀ s, partner (partner s) = s) ∧ (∀ s, partner s ≠ s) ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
        h (partner s).1 (rim (pieceSides (kind (partner s).1)) ((partner s).2 + v)) =
          relabelPoint (g.vertexMap (tet s.1, face s.1 s.2))⁻¹
            (h s.1 (rim (pieceSides (kind s.1)) (s.2 + t))) := by
  classical
  have := g.t2Space_space
  let := Fintype.ofFinite ι
  let Sd : Type := Σ i, Fin (pieceSides (kind i))
  let fc : Sd → τ × Fin 4 := fun s => (tet s.1, face s.1 s.2)
  let sd : Sd → ℝ → stdSimplex ℝ (Fin 4) := fun s u =>
    h s.1 (rim (pieceSides (kind s.1)) ((s.2 : ℕ) + u))
  have hsdc : ∀ s, Continuous (sd s) := continuous_lift_side hP
  have hmemD : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, h i z ∈ D i := fun i z hz =>
    (hP i).image_eq ▸ mem_image_of_mem _ hz
  have hzero : ∀ s : Sd, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ c,
      (sd s u : Fin 4 → ℝ) c = 0 ↔ c = (fc s).2 :=
    fun s u hu c => (hP s.1).side s.2 u hu c
  have hlift : ∀ q : Σ _ : τ, stdSimplex ℝ (Fin 4), Quot.mk g.Glued q ∈ S →
      ∃ i, tet i = q.1 ∧ q.2 ∈ D i := fun q hq => (hpart q.1 q.2).1 hq
  have hmemS : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, Quot.mk g.Glued ⟨tet i, h i z⟩ ∈ S := fun i z hz =>
    (hpart (tet i) _).2 ⟨i, rfl, hmemD i z hz⟩
  have huniq : ∀ r r' : Sd, tet r'.1 = tet r.1 → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      sd r' v = sd r u → r' = r ∧ v = u := by
    intro r r' et u hu v hv e
    obtain ⟨hi, hw⟩ := eq_of_lift_eq hP hdisj (rim_mem_closedBall _ _) (rim_mem_closedBall _ _) et e
    exact side_eq_of_rim_eq (sides := pieceSides ∘ kind) hu hv hi hw
  -- the side on the other side of a face
  have hfind : ∀ s : Sd, ∀ u ∈ Ioo (0 : ℝ) 1, ∃ r : Sd, fc r = g.partner (fc s) ∧
      ∃ v ∈ Ioo (0 : ℝ) 1, sd r v = relabelPoint (g.vertexMap (fc s))⁻¹ (sd s u) := fun s u hu => by
    obtain ⟨j, hj, hjD⟩ := hlift
      ⟨(g.partner (fc s)).1, relabelPoint (g.vertexMap (fc s))⁻¹ (sd s u)⟩
      (g.mk_mate (t := tet s.1) ((hzero s u hu _).2 rfl) ▸ hmemS _ _ (rim_mem_closedBall _ _))
    obtain ⟨l, v, hl, hv, e⟩ := (hP j).exists_side hjD
      (relabelPoint_eq_zero_iff g (t := tet s.1) (hzero s u hu))
    exact ⟨⟨j, l⟩, Prod.ext hj hl, v, hv, e⟩
  choose R hRfc hRv using hfind
  have hRconst : ∀ s, ∀ u hu, ∀ v hv, R s u hu = R s v hv := fun s => by
    let Rs : Ioo (0 : ℝ) 1 → Sd := fun u => R s u u.2
    have hcl : ∀ r, IsClosed (Rs ⁻¹' {r}) := fun r => by
      by_cases hr : fc r = g.partner (fc s)
      · have hC : IsClosed (sd r '' Icc (0 : ℝ) 1) := (isCompact_Icc.image (hsdc r)).isClosed
        convert hC.preimage (((continuous_relabelPoint (g.vertexMap (fc s))⁻¹).comp (hsdc s)).comp
          continuous_subtype_val) using 1
        ext u
        obtain ⟨v, hv, e⟩ := hRv s u u.2
        constructor
        · rintro rfl
          exact ⟨v, Ioo_subset_Icc_self hv, e⟩
        · rintro ⟨v', hv', e'⟩
          exact ((huniq (Rs u) r (congrArg Prod.fst (hr.trans (hRfc s u u.2).symm)) v hv v' hv'
            (e'.trans e.symm)).1).symm
      · convert isClosed_empty
        ext u
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun e => hr (e ▸ hRfc s u u.2)
    have hloc : IsLocallyConstant Rs := IsLocallyConstant.iff_isOpen_fiber.2 fun r => by
      rw [← isClosed_compl_iff, show (Rs ⁻¹' {r})ᶜ = ⋃ r' ∈ ({r}ᶜ : Set Sd), Rs ⁻¹' {r'} by
        ext; simp]
      exact (toFinite _).isClosed_biUnion fun r' _ => hcl r'
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    exact fun u hu v hv => hloc.apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨v, hv⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let partner : Sd → Sd := fun s => R s (1 / 2) hhalf
  have hfcp : ∀ s, fc (partner s) = g.partner (fc s) := fun s => hRfc s _ _
  have hback : ∀ s : Sd, ∀ x, relabelPoint (g.vertexMap (fc (partner s)))⁻¹
      (relabelPoint (g.vertexMap (fc s))⁻¹ x) = x := fun s x => by
    rw [hfcp, g.vertexMap_partner]
    ext c
    simp
  have hmate : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      sd (partner s) v = relabelPoint (g.vertexMap (fc s))⁻¹ (sd s t) := fun s t ht => by
    have e : R s t ht = partner s := hRconst s t ht _ hhalf
    exact e ▸ hRv s t ht
  have hpp : ∀ s, partner (partner s) = s := fun s => by
    obtain ⟨v, hv, e⟩ := hmate s _ hhalf
    obtain ⟨w, hw, e'⟩ := hmate (partner s) v hv
    rw [e, hback] at e'
    have et : fc (partner (partner s)) = fc s := by rw [hfcp, hfcp, g.partner_partner]
    exact (huniq s _ (congrArg Prod.fst et) _ hhalf w (Ioo_subset_Icc_self hw) e').1
  have hne : ∀ s, partner s ≠ s := fun s e => g.partner_ne (fc s)
    ((hfcp s).symm.trans (congrArg fc e))
  -- the closed arcs are exchanged
  have harc : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      sd (partner s) v = relabelPoint (g.vertexMap (fc s))⁻¹ (sd s t) := fun s =>
    exists_eq_of_Ioo (hsdc (partner s)) ((continuous_relabelPoint _).comp (hsdc s)) (hmate s)
  exact ⟨partner, hfcp, hpp, hne, harc⟩

omit [Finite τ] [Finite ι] in
/-- **Glued sides can be run through at the same pace**, each from one of its ends. -/
theorem exists_sideParam [Finite ι]
    {partner : (Σ i, Fin (pieceSides (kind i))) → (Σ i, Fin (pieceSides (kind i)))}
    (hfcp : ∀ s, (tet (partner s).1, face _ (partner s).2) = g.partner (tet s.1, face s.1 s.2))
    (hpp : ∀ s, partner (partner s) = s) (hne : ∀ s, partner s ≠ s)
    (harc : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      h (partner s).1 (rim (pieceSides (kind (partner s).1)) ((partner s).2 + v)) =
        relabelPoint (g.vertexMap (tet s.1, face s.1 s.2))⁻¹
          (h s.1 (rim (pieceSides (kind s.1)) (s.2 + t)))) :
    ∃ (vv : (Σ i, Fin (pieceSides (kind i))) → ℝ → ℝ)
      (fl : (Σ i, Fin (pieceSides (kind i))) → Bool),
      (∀ s, ContinuousOn (vv s) (Icc (0 : ℝ) 1) ∧ vv s 0 = 0 ∧ vv s 1 = 1 ∧
        StrictMonoOn (vv s) (Icc (0 : ℝ) 1) ∧ MapsTo (vv s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
        h (partner s).1 (rim (pieceSides (kind (partner s).1))
            ((partner s).2 + vv (partner s) (turnParam (fl s) t))) =
          relabelPoint (g.vertexMap (tet s.1, face s.1 s.2))⁻¹
            (h s.1 (rim (pieceSides (kind s.1)) (s.2 + vv s t))) := by
  classical
  let Sd : Type := Σ i, Fin (pieceSides (kind i))
  let fc : Sd → τ × Fin 4 := fun s => (tet s.1, face s.1 s.2)
  let sd : Sd → ℝ → stdSimplex ℝ (Fin 4) := fun s u =>
    h s.1 (rim (pieceSides (kind s.1)) ((s.2 : ℕ) + u))
  have hsdc : ∀ s, Continuous (sd s) := continuous_lift_side hP
  have hback : ∀ s : Sd, ∀ x, relabelPoint (g.vertexMap (fc (partner s)))⁻¹
      (relabelPoint (g.vertexMap (fc s))⁻¹ x) = x := fun s x => by
    rw [show fc (partner s) = g.partner (fc s) from hfcp s, g.vertexMap_partner]
    ext c
    simp
  choose! u hum hue using harc
  have hui : ∀ s, InjOn (u s) (Icc (0 : ℝ) 1) := fun s a ha b hb e => injOn_lift_side hP s ha hb
    ((Function.LeftInverse.injective (hback s)) (by rw [← hue s a ha, e, hue s b hb]))
  have hinv : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, u (partner s) (u s t) = t := fun s t ht => by
    have h1 := hue (partner s) _ (hum s t ht)
    rw [hue s t ht, hback, hpp] at h1
    exact injOn_lift_side hP s (hum _ _ (hum s t ht)) ht h1
  have hus : ∀ s, SurjOn (u s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun s y hy =>
    ⟨u (partner s) y, hum _ _ hy, by simpa [hpp] using hinv (partner s) y hy⟩
  have huc : ∀ s, ContinuousOn (u s) (Icc (0 : ℝ) 1) := fun s => by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨(relabelPoint (g.vertexMap (fc s))⁻¹ ∘ sd s) ⁻¹'
        (sd (partner s) '' (C ∩ Icc (0 : ℝ) 1)),
      ((isCompact_Icc.inter_left hC).image (hsdc _)).isClosed.preimage
        ((continuous_relabelPoint _).comp (hsdc s)), ?_⟩
    ext t
    constructor
    · rintro ⟨h1, ht⟩
      exact ⟨⟨u s t, ⟨h1, hum s t ht⟩, hue s t ht⟩, ht⟩
    · rintro ⟨⟨y, ⟨hyC, hy⟩, hye⟩, ht⟩
      refine ⟨?_, ht⟩
      rw [mem_preimage, injOn_lift_side hP _ (hum s t ht) hy ((hue s t ht).trans hye.symm)]
      exact hyC
  choose bb hbm hb0 hb1 using fun s => exists_turn_strictMonoOn (huc s) (hui s) (hum s) (hus s)
  -- the first side of a pair keeps its time, the other one follows
  have := Fintype.ofFinite ι
  set e := Fintype.equivFin Sd
  let lead : Sd → Prop := fun s => e s < e (partner s)
  have hor : ∀ s, lead s ∨ lead (partner s) := fun s => by
    simp only [lead, hpp]
    rcases lt_trichotomy (e s) (e (partner s)) with h | h | h
    · exact Or.inl h
    · exact (hne s (e.injective h.symm)).elim
    · exact Or.inr h
  have hnot : ∀ s, lead s → ¬lead (partner s) := fun s h h' => by
    simp only [lead, hpp] at h h'
    exact lt_asymm h h'
  have hturn : ∀ b : Bool, ContinuousOn (turnParam b) (Icc (0 : ℝ) 1) := fun b => by
    cases b
    · exact continuousOn_id.congr fun t _ => by simp [turnParam]
    · exact ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).congr fun t _ => by
        simp [turnParam]
  let vv : Sd → ℝ → ℝ := fun s =>
    if lead s then id else fun t => u (partner s) (turnParam (bb (partner s)) t)
  have hvv : ∀ s, ContinuousOn (vv s) (Icc (0 : ℝ) 1) ∧ vv s 0 = 0 ∧ vv s 1 = 1 ∧
      StrictMonoOn (vv s) (Icc (0 : ℝ) 1) ∧ MapsTo (vv s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro s
    by_cases hs : lead s
    · simp only [vv, if_pos hs]
      exact ⟨continuousOn_id, rfl, rfl, strictMonoOn_id, mapsTo_id _⟩
    · simp only [vv, if_neg hs]
      exact ⟨(huc _).comp (hturn _) fun _ ht => turnParam_mem_Icc.2 ht, hb0 _, hb1 _, hbm _,
        fun _ ht => hum _ _ (turnParam_mem_Icc.2 ht)⟩
  let fl : Sd → Bool := fun s => if lead s then bb s else bb (partner s)
  refine ⟨vv, fl, hvv, fun s t ht => ?_⟩
  rcases hor s with hs | hs
  · simp only [vv, fl, if_pos hs, if_neg (hnot s hs), hpp, turnParam_self, id_eq]
    exact hue s t ht
  · have hs' : ¬lead s := fun h' => hnot s h' hs
    simp only [vv, fl, if_pos hs, if_neg hs', id_eq]
    have h1 := hue (partner s) _ (turnParam_mem_Icc (b := bb (partner s)).2 ht)
    rw [hpp] at h1
    rw [h1]
    exact ((congrArg (fun r => relabelPoint (g.vertexMap (fc r))⁻¹ _) (hpp s).symm).trans
      (hback (partner s) _)).symm

omit [Finite τ] [Finite ι] in
/-- **Lifts paced along the sides**, so that glued sides are exchanged linearly. -/
theorem exists_pacedLift (hdisj : ∀ i j, i ≠ j → tet i = tet j → Disjoint (D i) (D j))
    {partner : (Σ i, Fin (pieceSides (kind i))) → (Σ i, Fin (pieceSides (kind i)))}
    {vv : (Σ i, Fin (pieceSides (kind i))) → ℝ → ℝ}
    {fl : (Σ i, Fin (pieceSides (kind i))) → Bool}
    (hvv : ∀ s, ContinuousOn (vv s) (Icc (0 : ℝ) 1) ∧ vv s 0 = 0 ∧ vv s 1 = 1 ∧
      StrictMonoOn (vv s) (Icc (0 : ℝ) 1) ∧ MapsTo (vv s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hexch : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      h (partner s).1 (rim (pieceSides (kind (partner s).1))
          ((partner s).2 + vv (partner s) (turnParam (fl s) t))) =
        relabelPoint (g.vertexMap (tet s.1, face s.1 s.2))⁻¹
          (h s.1 (rim (pieceSides (kind s.1)) (s.2 + vv s t)))) :
    ∃ k : ι → ℂ → stdSimplex ℝ (Fin 4),
      (∀ i, ContinuousOn (k i) (closedBall 0 1)) ∧
      (∀ i, k i '' closedBall 0 1 = D i) ∧
      (∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ a, (k i z : Fin 4 → ℝ) a ≠ 0) ∧
      (∀ s : Σ i, Fin (pieceSides (kind i)), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a,
        (k s.1 (rim (pieceSides (kind s.1)) (s.2 + t)) : Fin 4 → ℝ) a = 0 ↔ a = face s.1 s.2) ∧
      (∀ (s : Σ i, Fin (pieceSides (kind i))) a,
        (k s.1 (rim (pieceSides (kind s.1)) (s.2 + 1)) : Fin 4 → ℝ) a = 0 ↔
          a = face s.1 s.2 ∨ a = face s.1 (s.2 + 1)) ∧
      (∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
        k (partner s).1 (rim (pieceSides (kind (partner s).1))
            ((partner s).2 + turnParam (fl s) t)) =
          relabelPoint (g.vertexMap (tet s.1, face s.1 s.2))⁻¹
            (k s.1 (rim (pieceSides (kind s.1)) (s.2 + t)))) ∧
      ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
        tet j = tet i → k j w = k i z → j = i ∧ w = z := by
  choose F G hF hFm hGm hGF hFG hFr hFs using fun i =>
    exists_disc_reparam (NeZero.ne (pieceSides (kind i))) (fun l => vv ⟨i, l⟩)
      (fun l => (hvv ⟨i, l⟩).1) (fun l => (hvv ⟨i, l⟩).2.1) (fun l => (hvv ⟨i, l⟩).2.2.1)
      (fun l => (hvv ⟨i, l⟩).2.2.2.1)
  have hk : ∀ s : Σ i, Fin (pieceSides (kind i)), ∀ t ∈ Icc (0 : ℝ) 1,
      h s.1 (F s.1 (rim (pieceSides (kind s.1)) (s.2 + t))) =
        h s.1 (rim (pieceSides (kind s.1)) (s.2 + vv s t)) := fun s t ht => by
    simp only [hFs s.1 s.2 t ht, Sigma.eta]
  have hvI : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, vv s t ∈ Ioo (0 : ℝ) 1 := fun s t ht =>
    ⟨(hvv s).2.1 ▸ (hvv s).2.2.2.1 (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1,
      (hvv s).2.2.1 ▸ (hvv s).2.2.2.1 (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2⟩
  refine ⟨fun i z => h i (F i z), fun i => (hP i).continuousOn.comp (hF i) (hFm i), fun i => ?_,
    fun i z hz => (hP i).interior _ ?_, fun s t ht a => ?_, fun s a => ?_, fun s t ht => ?_,
    fun i z hz j w hw et e => ?_⟩
  · rw [← (hP i).image_eq]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨F i z, hFm i hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨G i z, hGm i hz, by simp only [hFG i z hz]⟩
  · exact mem_ball_zero_iff.2 <|
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hFm i (ball_subset_closedBall hz))) fun h1 =>
        (mem_ball_zero_iff.1 hz).ne ((hFr i z (ball_subset_closedBall hz)).1 h1)
  · beta_reduce
    rw [hk s t (Ioo_subset_Icc_self ht)]
    exact (hP s.1).side s.2 _ (hvI s t ht) a
  · beta_reduce
    rw [hk s 1 (right_mem_Icc.2 zero_le_one), (hvv s).2.2.1]
    exact (hP s.1).corner s.2 a
  · beta_reduce
    rw [hk s t ht, hk _ _ (turnParam_mem_Icc.2 ht)]
    exact hexch s t ht
  · obtain ⟨rfl, h2⟩ := eq_of_lift_eq hP hdisj (hFm i hz) (hFm j hw) et e
    exact ⟨rfl, by rw [← hGF j w hw, h2, hGF j z hz]⟩

end Sides

variable [Finite τ] [Finite ι]

omit [Finite τ] [Finite ι] in
/-- **Lifts with glued sides exchanged give a presentation.** -/
theorem exists_presentationLift_of_lift {tet : ι → τ} {kind : ι → Fin 10}
    {D : ι → Set (stdSimplex ℝ (Fin 4))} {k : ι → ℂ → stdSimplex ℝ (Fin 4)}
    {face : ∀ i, Fin (pieceSides (kind i)) → Fin 4}
    {partner : (Σ i, Fin (pieceSides (kind i))) → (Σ i, Fin (pieceSides (kind i)))}
    {fl : (Σ i, Fin (pieceSides (kind i))) → Bool}
    (hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔ ∃ i, tet i = t ∧ y ∈ D i)
    (hfcp : ∀ s, (tet (partner s).1, face _ (partner s).2) = g.partner (tet s.1, face s.1 s.2))
    (hpp : ∀ s, partner (partner s) = s) (hne : ∀ s, partner s ≠ s)
    (hface : ∀ i l, face i l ≠ face i (l + 1))
    (hkc : ∀ i, ContinuousOn (k i) (closedBall 0 1))
    (himage : ∀ i, k i '' closedBall 0 1 = D i)
    (hkint : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ a, (k i z : Fin 4 → ℝ) a ≠ 0)
    (hkz : ∀ s : Σ i, Fin (pieceSides (kind i)), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a,
      (k s.1 (rim (pieceSides (kind s.1)) (s.2 + t)) : Fin 4 → ℝ) a = 0 ↔ a = face s.1 s.2)
    (hcorner : ∀ (s : Σ i, Fin (pieceSides (kind i))) a,
      (k s.1 (rim (pieceSides (kind s.1)) (s.2 + 1)) : Fin 4 → ℝ) a = 0 ↔
        a = face s.1 s.2 ∨ a = face s.1 (s.2 + 1))
    (hpoint : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      k (partner s).1 (rim (pieceSides (kind (partner s).1))
          ((partner s).2 + turnParam (fl s) t)) =
        relabelPoint (g.vertexMap (tet s.1, face s.1 s.2))⁻¹
          (k s.1 (rim (pieceSides (kind s.1)) (s.2 + t))))
    (hksame : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
      tet j = tet i → k j w = k i z → j = i ∧ w = z) :
    ∃ (P : PolygonPresentation S ι) (h : ι → ℂ → stdSimplex ℝ (Fin 4)) (face : P.Side → Fin 4),
      PresentationLift P tet D h face ∧ P.sides = pieceSides ∘ kind := by
  classical
  let Sd : Type := Σ i, Fin (pieceSides (kind i))
  have hmemS : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, Quot.mk g.Glued ⟨tet i, k i z⟩ ∈ S := fun i z hz =>
    (hpart (tet i) _).2 ⟨i, rfl, himage i ▸ mem_image_of_mem _ hz⟩
  let f : ι → ℂ → S := fun i z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨_, hmemS i _ hz⟩
    else ⟨_, hmemS i 0 (mem_closedBall_self zero_le_one)⟩
  have hf : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1,
      (f i z : g.space) = Quot.mk g.Glued ⟨tet i, k i z⟩ := fun i z hz => by
    simp only [f, dif_pos hz]
  let P : PolygonPresentation S ι :=
    { sides := pieceSides ∘ kind
      two_le := fun i => (by decide : ∀ k, 2 ≤ pieceSides k) _
      map := f
      continuousOn := fun i => by
        rw [continuousOn_iff_continuous_domRestrict]
        have hc : Continuous fun z : closedBall (0 : ℂ) 1 => Quot.mk g.Glued ⟨tet i, k i z⟩ :=
          continuous_quot_mk.comp (continuous_sigmaMk.comp (hkc i).domRestrict)
        exact (hc.subtype_mk fun z : closedBall (0 : ℂ) 1 => hmemS i _ z.2).congr
          fun z => Subtype.ext (hf i z z.2).symm
      partner := partner
      partner_partner := hpp
      partner_ne := hne
      flipped := fl
      glue := fun s t ht => Subtype.ext <| by
        rw [hf _ _ (rim_mem_closedBall _ _), hf _ _ (rim_mem_closedBall _ _)]
        change Quot.mk g.Glued ⟨tet s.1, k s.1 (rim (pieceSides (kind s.1)) (s.2 + t))⟩ = _
        rw [g.mk_mate (t := tet s.1)
          (lift_side_eq_zero (hkc s.1) (fun t' ht' => (hkz s t' ht' _).2 rfl) ht)]
        refine congrArg (Quot.mk g.Glued) (Sigma.ext (congrArg Prod.fst (hfcp s)).symm
          (heq_of_eq (hpoint s t ht).symm))
      cover := fun y => by
        obtain ⟨q, hq⟩ := Quot.exists_rep (y : g.space)
        obtain ⟨i, hi, hiD⟩ := (hpart q.1 q.2).1 (show Quot.mk g.Glued q ∈ S from hq.symm ▸ y.2)
        obtain ⟨z, hz, hzq⟩ := (himage i).symm ▸ hiD
        refine ⟨i, z, hz, Subtype.ext ?_⟩
        rw [hf i _ hz, ← hq]
        exact congrArg _ (Sigma.ext hi (heq_of_eq hzq))
      interior_inj := fun i z hz j w hw e' => by
        have hz' := ball_subset_closedBall hz
        have e1 := congrArg Subtype.val e'.symm
        rw [hf i z hz', hf j w hw] at e1
        obtain ⟨et, e2⟩ := Sigma.mk.inj_iff.1 (eq_of_mk_eq_of_interior (hkint i z hz) e1)
        exact hksame i z hz' j w hw et.symm (eq_of_heq e2).symm
      side_inj := fun s t ht j w hw e' => by
        have ht' := Ioo_subset_Icc_self ht
        have e1 := congrArg Subtype.val e'.symm
        rw [hf _ _ (rim_mem_closedBall _ _), hf j w hw] at e1
        rcases eq_or_eq_of_mk_eq_of_face (hkz s t ht) e1 with e2 | e2
        · obtain ⟨et, e3⟩ := Sigma.mk.inj_iff.1 e2
          exact Or.inl (hksame _ _ (rim_mem_closedBall _ _) j w hw et (eq_of_heq e3))
        · obtain ⟨et, e3⟩ := Sigma.mk.inj_iff.1 e2
          exact Or.inr (hksame _ _ (rim_mem_closedBall _ _) j w hw
            (et.trans (congrArg Prod.fst (hfcp s)).symm)
            ((eq_of_heq e3).trans (hpoint s t ht').symm)) }
  refine ⟨P, k, fun s => face s.1 s.2, ?_, rfl⟩
  have hnext : ∀ s : Sd, (P.next s : Sd) = ⟨s.1, (s.2 + 1 : Fin (pieceSides (kind s.1)))⟩ :=
    fun s => Sigma.ext rfl
      (heq_of_eq (Fin.ext (show _ = ((s.2 + 1 : Fin (pieceSides (kind s.1))) : ℕ) by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]; rfl)))
  exact
    { continuousOn := hkc
      injOn := fun i z hz w hw e' => (hksame i w hw i z hz rfl e').2
      image_eq := himage
      interior := hkint
      side := hkz
      corner := fun s a => by
        rw [hnext s]
        exact hcorner s a
      face_ne := fun s => by rw [hnext s]; exact hface _ _
      map_eq := hf
      partner_face := hfcp
      partner_point := hpoint }

/-- **Surfaces made of pieces have lifted presentations.** -/
theorem exists_presentationLift (tet : ι → τ) (kind : ι → Fin 10)
    (D : ι → Set (stdSimplex ℝ (Fin 4))) (hD : ∀ i, IsPieceOfType (kind i) (D i))
    (hdisj : ∀ i j, i ≠ j → tet i = tet j → Disjoint (D i) (D j))
    (hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔ ∃ i, tet i = t ∧ y ∈ D i) :
    ∃ (P : PolygonPresentation S ι) (h : ι → ℂ → stdSimplex ℝ (Fin 4)) (face : P.Side → Fin 4),
      PresentationLift P tet D h face ∧ P.sides = pieceSides ∘ kind := by
  choose h face hP using fun i => exists_piece_polygon (hD i)
  obtain ⟨partner, hfcp, hpp, hne, harc⟩ := exists_partnerSide hP hdisj hpart
  obtain ⟨vv, fl, hvv, hexch⟩ := exists_sideParam hP hfcp hpp hne harc
  obtain ⟨k, hkc, himage, hkint, hkz, hcorner, hpoint, hksame⟩ :=
    exists_pacedLift hP hdisj hvv hexch
  exact exists_presentationLift_of_lift hpart hfcp hpp hne (fun i => (hP i).face_ne) hkc himage
    hkint hkz hcorner hpoint hksame

end NormalSurfaces
