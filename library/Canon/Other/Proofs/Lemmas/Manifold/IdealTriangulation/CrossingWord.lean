import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingCover
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FareyCocycle
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The word of crossed edges

A path that runs through the faces of an ideal triangulation, from one side to another side in
each, spells a word in a free group on the edges. The word is reduced, so it determines the sides
that are crossed, and the covering with free groups as fibres reads it off from a lift of the path.

## Main definitions

* `Canon.IdealTriangulation.freeSheets`: the permutations defining this covering.
* `Canon.IdealTriangulation.CrossesAlong`: a path running through the faces side by side.
* `Canon.IdealTriangulation.CrossesTo`: its combinatorics.

## Main results

* `Canon.IdealTriangulation.CrossesTo.eq_of_sidesWord_eq`: the word determines the sides.
* `Canon.IdealTriangulation.CrossesAlong.sheet_eq`: the lift ends on the sheet of the word.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Of three sides on one edge two are the same. -/
lemma eq_or_eq_of_sides_eq {p q r : Fin T.numFaces × Fin 3} (hpq : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) (h' : T.side r.1 r.2 = T.side q.1 q.2) :
    r = p ∨ r = q := by
  by_cases hr : r = q
  exacts [.inr hr, .inl (T.gluing.eq_of_third_dart (p := q) h' h hr hpq)]

/-- The weight of a side: trivial for the primary dart on an edge, its letter for the other. -/
def sideWeight (h : Fin T.numFaces × Fin 3) : FreeGroup (Fin T.numEdges) :=
  if T.primaryDart (T.side h.1 h.2) = h then 1 else FreeGroup.of (T.side h.1 h.2)

/-- The permutations of the covering that records the word of crossed edges. -/
def freeSheets (f : Fin T.numFaces) (k : Fin 3) : Equiv.Perm (FreeGroup (Fin T.numEdges)) :=
  Equiv.mulLeft (T.sideWeight (f, k))

/-- The letter of leaving a face through a side. -/
def exitLetter (h : Fin T.numFaces × Fin 3) : Fin T.numEdges × Bool :=
  (T.side h.1 h.2, !decide (T.primaryDart (T.side h.1 h.2) = h))

/-- The word of a list of sides left one after the other, the last one first. -/
def sidesWord (H : List (Fin T.numFaces × Fin 3)) : FreeGroup (Fin T.numEdges) :=
  FreeGroup.mk (H.reverse.map T.exitLetter)

/-- A boundary side has trivial weight. -/
lemma sideWeight_of_isBoundary {h : Fin T.numFaces × Fin 3}
    (hb : (T.edge (T.side h.1 h.2)).IsBoundary) : T.sideWeight h = 1 := by
  obtain ⟨x, hx⟩ := ncard_eq_one.1 ((T.gluing_isBoundaryEdge_iff _).2 hb)
  refine if_pos ((hx.subset (T.side_primaryDart _) : T.primaryDart _ = x).trans ?_)
  exact (hx.subset (show h ∈ T.gluing.incidences (T.side h.1 h.2) from rfl) : h = x).symm

/-- Crossing an edge multiplies by the letter of the side that is left. -/
lemma inv_sideWeight_mul_sideWeight {h s : Fin T.numFaces × Fin 3} (hne : s ≠ h)
    (he : T.side s.1 s.2 = T.side h.1 h.2) :
    (T.sideWeight s)⁻¹ * T.sideWeight h = FreeGroup.mk [T.exitLetter h] := by
  have hc := T.eq_or_eq_of_sides_eq hne he (T.side_primaryDart _)
  simp only [sideWeight, exitLetter, he]
  rcases hc with hc | hc
  · have hc' : T.primaryDart (T.side h.1 h.2) ≠ h := by rw [hc]; exact hne
    simp [hc, hne]
    rfl
  · have hc' : T.primaryDart (T.side h.1 h.2) ≠ s := by rw [hc]; exact hne.symm
    simp [hc, hne.symm, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

/-- The letter of a side determines it. -/
lemma exitLetter_injective : Function.Injective T.exitLetter := by
  intro p q h
  obtain ⟨he, hb⟩ := Prod.mk.inj h
  rw [Bool.not_inj_iff, decide_eq_decide, he] at hb
  by_contra hne
  rcases T.eq_or_eq_of_sides_eq hne he (T.side_primaryDart _) with e | e
  · exact hne (e.symm.trans (hb.1 e))
  · exact hne ((hb.2 e).symm.trans e)

/-- The corner of a face between two of its sides. -/
def turnCorner (s h : Fin T.numFaces × Fin 3) : Fin T.numFaces × Fin 3 :=
  if h.2 + 1 = s.2 then h else s

/-- Entering a face through the side `s`, one crosses the sides `H` in turn and stops at the side
`t`, using in each face a corner at which `c` is positive. -/
inductive CrossesTo (c : Fin T.numFaces × Fin 3 → ℕ) :
    Fin T.numFaces × Fin 3 → List (Fin T.numFaces × Fin 3) → Fin T.numFaces × Fin 3 → Prop
  | last {s t} : s.1 = t.1 → s ≠ t → 0 < c (T.turnCorner s t) → CrossesTo c s [] t
  | cross {s h s' H t} : s.1 = h.1 → s ≠ h → 0 < c (T.turnCorner s h) →
      T.side s'.1 s'.2 = T.side h.1 h.2 → s' ≠ h → CrossesTo c s' H t →
      CrossesTo c s (h :: H) t

namespace CrossesTo

variable {T} {c c' : Fin T.numFaces × Fin 3 → ℕ} {s s' t t' : Fin T.numFaces × Fin 3}
  {H H' : List (Fin T.numFaces × Fin 3)}

/-- The word of crossed edges is reduced. -/
lemma isReduced (hc : T.CrossesTo c s H t) : FreeGroup.IsReduced (H.map T.exitLetter) := by
  induction hc with
  | last => exact FreeGroup.IsReduced.nil
  | @cross s h s' H t _ _ _ he hne h' ih =>
    cases h' with
    | last => exact FreeGroup.IsReduced.singleton
    | @cross _ g _ H _ _ hsg _ _ _ _ =>
      refine FreeGroup.isReduced_cons_cons.2 ⟨fun e => ?_, ih⟩
      rcases T.eq_or_eq_of_sides_eq hne he (show T.side g.1 g.2 = T.side h.1 h.2 from e.symm)
        with rfl | rfl
      exacts [absurd rfl hsg, rfl]

/-- The word determines the crossed sides. -/
theorem eq_of_sidesWord_eq (h : T.CrossesTo c s H t) (h' : T.CrossesTo c' s' H' t')
    (e : T.sidesWord H = T.sidesWord H') : H = H' := by
  have key : ∀ {c s H t}, T.CrossesTo c s H t →
      FreeGroup.IsReduced ((H.reverse).map T.exitLetter) := fun hc => by
    rw [List.map_reverse, FreeGroup.IsReduced, List.isChain_reverse]
    exact hc.isReduced.imp fun a b hab e => (hab e.symm).symm
  have := FreeGroup.reduce.sound e
  rw [(key h).reduce_eq, (key h').reduce_eq] at this
  exact List.reverse_injective (List.map_injective_iff.2 T.exitLetter_injective this)

/-- The crossed sides determine the last face. -/
theorem fst_eq (h : T.CrossesTo c s H t) (h' : T.CrossesTo c' s H t') : t'.1 = t.1 := by
  induction h with
  | last hf => cases h' with | last hf' => exact hf'.symm.trans hf
  | @cross s g s₁ H t _ _ _ he hne _ ih =>
    cases h' with
    | cross _ _ _ he' hne' h₁ =>
      rcases T.eq_or_eq_of_sides_eq hne he he' with rfl | rfl
      exacts [ih h₁, absurd rfl hne']

end CrossesTo

/-- Between the times `a` and `b` the path runs in a face from its side `s` to its side `h`. -/
structure TurnsAcross (γ : ℝ → S.carrier) (a b : ℝ) (s h : Fin T.numFaces × Fin 3) : Prop where
  lt : a < b
  fst_eq : s.1 = h.1
  ne : s ≠ h
  left_mem : γ a ∈ (T.edge (T.side s.1 s.2)).inner
  right_mem : γ b ∈ (T.edge (T.side h.1 h.2)).inner
  mapsTo : MapsTo γ (Ioo a b) (T.openFace s.1)
  left_sector : ∀ᶠ u in 𝓝[>] a, γ u ∈ T.face s.1 '' stdTriangleSector s.2
  right_sector : ∀ᶠ u in 𝓝[<] b, γ u ∈ T.face h.1 '' stdTriangleSector h.2

variable {T} in
/-- A path that turns across a face does so backwards when it is run backwards. -/
lemma TurnsAcross.reverse {γ : ℝ → S.carrier} {a b : ℝ} {s h : Fin T.numFaces × Fin 3}
    (hr : T.TurnsAcross γ a b s h) : T.TurnsAcross (fun u => γ (1 - u)) (1 - b) (1 - a) h s := by
  have hto : Tendsto (fun u : ℝ => 1 - u) (𝓝[>] (1 - b)) (𝓝[<] b) :=
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun u : ℝ => 1 - u).tendsto' _ _
      (sub_sub_self 1 b)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun u (hu : 1 - b < u) => show 1 - u < b by linarith⟩
  have hto' : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] (1 - a)) (𝓝[>] a) :=
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun u : ℝ => 1 - u).tendsto' _ _
      (sub_sub_self 1 a)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun u (hu : u < 1 - a) => show a < 1 - u by linarith⟩
  exact ⟨by linarith [hr.lt], hr.fst_eq.symm, hr.ne.symm, by simpa using hr.right_mem,
    by simpa using hr.left_mem,
    fun u hu => hr.fst_eq ▸ hr.mapsTo ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    hto.eventually hr.right_sector, hto'.eventually hr.left_sector⟩

/-- From the time `a`, when it enters a face through the side `s`, to the time `e` the path runs
through the faces, crossing the sides `H` and stopping at the side `t`, in each face at a corner
where `c` is positive. -/
inductive CrossesAlong (γ : ℝ → S.carrier) (c : Fin T.numFaces × Fin 3 → ℕ) :
    ℝ → Fin T.numFaces × Fin 3 → List (Fin T.numFaces × Fin 3) → ℝ →
      Fin T.numFaces × Fin 3 → Prop
  | last {a e s t} : T.TurnsAcross γ a e s t → 0 < c (T.turnCorner s t) →
      CrossesAlong γ c a s [] e t
  | cross {a b e s h s' H t} : T.TurnsAcross γ a b s h → 0 < c (T.turnCorner s h) →
      T.side s'.1 s'.2 = T.side h.1 h.2 → s' ≠ h → CrossesAlong γ c b s' H e t →
      CrossesAlong γ c a s (h :: H) e t

namespace CrossesAlong

variable {T} {γ : ℝ → S.carrier} {c : Fin T.numFaces × Fin 3 → ℕ} {a e : ℝ}
  {s t : Fin T.numFaces × Fin 3} {H : List (Fin T.numFaces × Fin 3)}

/-- The combinatorics of a path through the faces. -/
lemma crossesTo (h : T.CrossesAlong γ c a s H e t) : T.CrossesTo c s H t := by
  induction h with
  | last hr hc => exact .last hr.fst_eq hr.ne hc
  | cross hr hc he hne _ ih => exact .cross hr.fst_eq hr.ne hc he hne ih

/-- Time runs forward along a path through the faces. -/
lemma lt (h : T.CrossesAlong γ c a s H e t) : a < e := by
  induction h with
  | last hr => exact hr.lt
  | cross hr _ _ _ _ ih => exact hr.lt.trans ih

/-- A path through the faces starts and stops on the edges of its first and last sides. -/
lemma ends_mem (h : T.CrossesAlong γ c a s H e t) :
    γ a ∈ (T.edge (T.side s.1 s.2)).inner ∧ γ e ∈ (T.edge (T.side t.1 t.2)).inner := by
  induction h with
  | last hr => exact ⟨hr.left_mem, hr.right_mem⟩
  | cross hr _ _ _ _ ih => exact ⟨hr.left_mem, ih.2⟩

/-- A path through the faces is prolonged across the side it stops at. -/
lemma snoc {b : ℝ} {s' h : Fin T.numFaces × Fin 3} (hp : T.CrossesAlong γ c a s H b t)
    (hr : T.TurnsAcross γ b e s' h) (hc : 0 < c (T.turnCorner s' h))
    (he : T.side s'.1 s'.2 = T.side t.1 t.2) (hne : s' ≠ t) :
    T.CrossesAlong γ c a s (H ++ [t]) e h := by
  induction hp with
  | last hr₀ hc₀ => exact .cross hr₀ hc₀ he hne (.last hr hc)
  | cross hr₀ hc₀ he₀ hne₀ _ ih => exact .cross hr₀ hc₀ he₀ hne₀ (ih hr he hne)

/-- A path through the faces run backwards runs through them backwards. -/
lemma reverse (hp : T.CrossesAlong γ c a s H e t) :
    ∃ H', T.CrossesAlong (fun u => γ (1 - u)) c (1 - e) t H' (1 - a) s := by
  have hturn : ∀ {s h : Fin T.numFaces × Fin 3}, s.1 = h.1 → s ≠ h →
      T.turnCorner h s = T.turnCorner s h := fun {s h} hf hne => by
    have key : ∀ x y : Fin 3, x ≠ y → (x + 1 = y ↔ ¬y + 1 = x) := by decide
    have h2 : s.2 ≠ h.2 := fun e => hne (Prod.ext hf e)
    simp only [turnCorner]
    split_ifs with h₁ h₂ h₂
    exacts [absurd h₂ ((key _ _ h2).1 h₁), rfl, rfl, absurd ((key _ _ h2).2 h₂) h₁]
  induction hp with
  | last hr hc =>
    exact ⟨[], .last hr.reverse ((congrArg c (hturn hr.fst_eq hr.ne)).trans_gt hc)⟩
  | cross hr hc he hne _ ih =>
    obtain ⟨H', h'⟩ := ih
    exact ⟨_, h'.snoc hr.reverse ((congrArg c (hturn hr.fst_eq hr.ne)).trans_gt hc) he.symm
      hne.symm⟩

end CrossesAlong

variable [TopologicalSpace (FreeGroup (Fin T.numEdges))]
  [DiscreteTopology (FreeGroup (Fin T.numEdges))]

/-- Across a face the sheet read in the stars of the two sides changes by their weights. -/
lemma TurnsAcross.exists_sheet {γ : ℝ → S.carrier} {a b : ℝ} {s h : Fin T.numFaces × Fin 3}
    (hr : T.TurnsAcross γ a b s h) {G : ℝ → T.CrossingSpace T.freeSheets}
    (hG : ContinuousOn G (Icc a b))
    (hp : ∀ u ∈ Icc a b, (T.crossingProj T.freeSheets (G u)).1 = γ u) :
    ∃ x, T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (G a) = T.sideWeight s * x ∧
      T.sheet T.freeSheets (.inr (T.side h.1 h.2)) (G b) = T.sideWeight h * x := by
  have hab := hr.lt
  have hconst : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b,
      T.sheet T.freeSheets (.inl s.1) (G u) = T.sheet T.freeSheets (.inl s.1) (G v) :=
    fun u hu v hv =>
    T.sheet_eq_of_isPreconnected (c := .inl s.1) _ isPreconnected_Ioo (hG.mono Ioo_subset_Icc_self)
      (fun w hw => show (T.crossingProj _ (G w)).1 ∈ T.openFace s.1 by
        rw [hp w (Ioo_subset_Icc_self hw)]; exact hr.mapsTo hw) hu hv
  obtain ⟨m, hm⟩ := (nonempty_Ioo.2 hab : (Ioo a b).Nonempty)
  have key : ∀ (p : Fin T.numFaces × Fin 3) (u₀ : ℝ) (F : Filter ℝ), p.1 = s.1 → u₀ ∈ Icc a b →
      F.NeBot → F ≤ 𝓝[Icc a b] u₀ → (∀ᶠ u in F, u ∈ Ioo a b) →
      γ u₀ ∈ (T.edge (T.side p.1 p.2)).inner →
      (∀ᶠ u in F, γ u ∈ T.face p.1 '' stdTriangleSector p.2) →
      T.sheet T.freeSheets (.inr (T.side p.1 p.2)) (G u₀) =
        T.sideWeight p * T.sheet T.freeSheets (.inl s.1) (G m) := by
    intro p u₀ F hp1 hu₀ hF hle hI hin hsec
    have hev := (hG u₀ hu₀).eventually (T.eventually_sheet_eq T.freeSheets
      (c := .inr (T.side p.1 p.2))
      (show (T.crossingProj _ (G u₀)).1 ∈ T.edgeStar _ by rw [hp u₀ hu₀]; exact .inl hin))
    obtain ⟨u, hu, huI, hus⟩ := ((hev.filter_mono hle).and (hI.and hsec)).exists
    rw [← hu, T.sheet_edgeStar T.freeSheets (by rw [hp u (Ioo_subset_Icc_self huI)]; exact hus),
      hp1, hconst u huI m hm]
    obtain ⟨p₁, p₂⟩ := p
    obtain rfl : p₁ = s.1 := hp1
    rfl
  refine ⟨T.sheet T.freeSheets (.inl s.1) (G m),
    key s a (𝓝[>] a) rfl (left_mem_Icc.2 hab.le) inferInstance ?_ (Ioo_mem_nhdsGT hab)
      hr.left_mem hr.left_sector,
    key h b (𝓝[<] b) hr.fst_eq.symm (right_mem_Icc.2 hab.le) inferInstance ?_
      (Ioo_mem_nhdsLT hab) hr.right_mem hr.right_sector⟩
  · exact (nhdsWithin_Ioc_eq_nhdsGT hab).symm.trans_le (nhdsWithin_mono _ Ioc_subset_Icc_self)
  · exact (nhdsWithin_Ico_eq_nhdsLT hab).symm.trans_le (nhdsWithin_mono _ Ico_subset_Icc_self)

/-- **The lift of a path through the faces ends on the sheet of its word.** -/
theorem CrossesAlong.sheet_eq {γ : ℝ → S.carrier} {c : Fin T.numFaces × Fin 3 → ℕ} {a e : ℝ}
    {s t : Fin T.numFaces × Fin 3} {H : List (Fin T.numFaces × Fin 3)}
    (hc : T.CrossesAlong γ c a s H e t) {G : ℝ → T.CrossingSpace T.freeSheets}
    (hG : ContinuousOn G (Icc a e))
    (hp : ∀ u ∈ Icc a e, (T.crossingProj T.freeSheets (G u)).1 = γ u) :
    T.sheet T.freeSheets (.inr (T.side t.1 t.2)) (G e) = T.sideWeight t * (T.sidesWord H *
      ((T.sideWeight s)⁻¹ * T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (G a))) := by
  induction hc with
  | last hr =>
    obtain ⟨x, hxa, hxb⟩ := hr.exists_sheet T hG hp
    rw [hxa, hxb, inv_mul_cancel_left, sidesWord, List.reverse_nil, List.map_nil,
      ← FreeGroup.one_eq_mk, one_mul]
  | @cross a b e s h s' H t hr _ he hne hc ih =>
    have hbe := hc.lt
    have hab := hr.lt
    obtain ⟨x, hxa, hxb⟩ := hr.exists_sheet T (hG.mono (Icc_subset_Icc_right hbe.le))
      fun u hu => hp u (Icc_subset_Icc_right hbe.le hu)
    rw [ih (hG.mono (Icc_subset_Icc_left hab.le)) fun u hu => hp u (Icc_subset_Icc_left hab.le hu),
      he, hxb, hxa, inv_mul_cancel_left, ← mul_assoc (T.sideWeight s')⁻¹,
      T.inv_sideWeight_mul_sideWeight hne he]
    simp only [sidesWord, List.reverse_cons, List.map_append, List.map_singleton,
      ← FreeGroup.mul_mk, mul_assoc]

end Canon.IdealTriangulation

end
