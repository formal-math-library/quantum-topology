import Canon.Lemmas.RibbonDiagram.Sweep.FaceClasses
import Canon.Lemmas.RibbonDiagram.Sweep.Code

/-!
# Balanced lists of corners are states

If only the last cap of a finished picture joins a region to itself, the lists of corners that
are balanced at the end, for a cut of a strand, are the states of the potential function
relative to the arc of the strand.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

variable {R : Type*} [CommRing R] {es : List (SweepEvent C)} {s : LinkState C}

/-- The number of places of a list, zipped with the values of a function, at which a property
holds. -/
theorem countP_zip_ofFn {α β : Type*} (L : List α) {n : ℕ} (hn : L.length = n) (g : Fin n → β)
    (p : α × β → Bool) :
    (L.zip (List.ofFn g)).countP p =
      (Finset.univ.filter fun c : Fin n => p (L[c.1]'(hn ▸ c.2), g c) = true).card := by
  subst hn
  have h : L.zip (List.ofFn g) = List.ofFn fun c : Fin L.length => (L[c.1], g c) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [h, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter, Fin.univ_def]
  simp [Finset.card, Finset.filter, Function.comp_def]

/-- The regions seen by the darts are hit exactly once by the corners of a list and the two
sides of an arc, exactly when the corners avoid the two sides, lie in different regions and
fill the other regions. -/
theorem card_corner_add_cut_eq_one_iff {n F : ℕ} (K : Fin n × ZMod 4 → ℕ) (nm : ℕ → ℕ)
    (f : Fin n → ZMod 4) (b e : Fin n × ZMod 4) (h1 : ∀ d, ∃ a < F, K d = nm a)
    (h2 : ∀ a < F, ∃ d, K d = nm a) (h3 : K b ≠ K e) :
    (∀ a < F, (Finset.univ.filter fun c => K (c, f c) = nm a).card +
        ((if K b = nm a then 1 else 0) + if K e = nm a then 1 else 0) = 1) ↔
      (∀ c, K (c, f c) ≠ K b ∧ K (c, f c) ≠ K e) ∧
        (∀ c c', K (c, f c) = K (c', f c') → c = c') ∧
        ∀ d, K d = K b ∨ K d = K e ∨ ∃ c, K d = K (c, f c) := by
  constructor
  · intro H
    refine ⟨fun c => ?_, fun c c' hcc => ?_, fun d => ?_⟩
    · obtain ⟨a, ha, hc⟩ := h1 (c, f c)
      have hH := H a ha
      have hpos : 0 < (Finset.univ.filter fun c => K (c, f c) = nm a).card :=
        Finset.card_pos.2 ⟨c, by simp [hc]⟩
      rw [hc]
      constructor
      · intro hb
        rw [if_pos hb.symm] at hH
        omega
      · intro he
        rw [if_pos he.symm] at hH
        split_ifs at hH <;> omega
    · obtain ⟨a, ha, hc⟩ := h1 (c, f c)
      have hH := H a ha
      have hle : (Finset.univ.filter fun c => K (c, f c) = nm a).card ≤ 1 := by omega
      exact Finset.card_le_one.1 hle c (by simp [hc]) c' (by simp [← hcc, hc])
    · obtain ⟨a, ha, hd⟩ := h1 d
      have hH := H a ha
      by_cases hb : K b = nm a
      · exact Or.inl (hd.trans hb.symm)
      · by_cases he : K e = nm a
        · exact Or.inr (Or.inl (hd.trans he.symm))
        · rw [if_neg hb, if_neg he] at hH
          have hpos : 0 < (Finset.univ.filter fun c => K (c, f c) = nm a).card := by omega
          obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
          have hc' : K (c, f c) = nm a := by simpa using hc
          exact Or.inr (Or.inr ⟨c, hd.trans hc'.symm⟩)
  · rintro ⟨hA, hB, hC⟩ a ha
    obtain ⟨d, hd⟩ := h2 a ha
    rcases hC d with h | h | ⟨c, hc⟩
    · have hb : K b = nm a := h.symm.trans hd
      have he : K e ≠ nm a := fun he => h3 (hb.trans he.symm)
      have h0 : (Finset.univ.filter fun c => K (c, f c) = nm a) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun c _ hc => (hA c).1 (hc.trans hb.symm)
      rw [h0, if_pos hb, if_neg he, Finset.card_empty]
    · have he : K e = nm a := h.symm.trans hd
      have hb : K b ≠ nm a := fun hb => h3 (hb.trans he.symm)
      have h0 : (Finset.univ.filter fun c => K (c, f c) = nm a) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun c _ hc => (hA c).2 (hc.trans he.symm)
      rw [h0, if_neg hb, if_pos he, Finset.card_empty]
    · have hca : K (c, f c) = nm a := hc.symm.trans hd
      have hb : K b ≠ nm a := fun hb => (hA c).1 (hca.trans hb.symm)
      have he : K e ≠ nm a := fun he => (hA c).2 (hca.trans he.symm)
      have h1' : (Finset.univ.filter fun c => K (c, f c) = nm a) = {c} := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hB c' c (h.trans hca.symm), fun h => h ▸ hca⟩
      rw [h1', if_neg hb, if_neg he, Finset.card_singleton]

/-- If only the last cap joins a region to itself, a list of corners is balanced at the end,
for a cut of a strand of the arc of the dart `b`, exactly when it is a state of the potential
function relative to `b`. -/
theorem balanced_iff_isPotentialState
    (hfit : AllFit (es ++ [SweepEvent.cap 0]) emptyPicture)
    (hdraw : drawAll (es ++ [SweepEvent.cap 0]) emptyPicture = ([], s))
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (hself : (regionRun es emptyPicture RegionState.init).selfMerges = 0)
    {t q : ℕ} (ht : t ≤ es.length) (hq : q < (drawAll (es.take t) emptyPicture).1.length)
    (b : Fin s.crossings.length × ZMod 4)
    (hb : s.arcAt b = s.name ((drawAll (es.take t) emptyPicture).1[q]).1)
    (f : Fin s.crossings.length → ZMod 4) :
    (regionRun es emptyPicture RegionState.init).Balanced
        [(regionRun (es.take t) emptyPicture RegionState.init).row.getD q 0,
          (regionRun (es.take t) emptyPicture RegionState.init).row.getD (q + 1) 0]
        ([false, false, false], List.ofFn f) ↔
      LinkPoly.IsPotentialState (s.diagram h₁ h₂ hχ) b f := by
  obtain ⟨es', hes', hlen, hsm, hname, hfresh, hcorners⟩ :=
    exists_eq_append_cap hfit hdraw (by simp)
  obtain rfl : es' = es := (List.append_inj_left' hes' rfl).symm
  have hreachf := reach_drawAll Reach.init (es' ++ [SweepEvent.cap 0]) hfit
  rw [hdraw] at hreachf
  have hreach := reach_drawAll Reach.init es' (allFit_append.1 hfit).1
  rw [hself] at hsm
  -- the regions seen by the darts, before and after the last cap
  have hK : ∀ d : Fin s.crossings.length × ZMod 4,
      (regionRun (es' ++ [SweepEvent.cap 0]) emptyPicture RegionState.init).kappa d =
        (regionRun es' emptyPicture RegionState.init).kappa d := by
    intro d
    simp only [RegionState.kappa, RegionState.corner, hname, hcorners]
  have hSF : ∀ d e : Fin s.crossings.length × ZMod 4,
      LinkPoly.SameFace (s.diagram h₁ h₂ hχ) d e ↔
        (regionRun es' emptyPicture RegionState.init).kappa d =
          (regionRun es' emptyPicture RegionState.init).kappa e := by
    intro d e
    rw [← hK, ← hK]
    exact ⟨hreachf.kappa_eq_of_sameFace h₁ h₂ hχ, hreachf.sameFace_of_kappa_eq h₁ h₂ hχ hsm⟩
  have hne : (regionRun es' emptyPicture RegionState.init).kappa b ≠
      (regionRun es' emptyPicture RegionState.init).kappa (s.edge b) := by
    rw [← hK, ← hK]
    exact hreachf.kappa_ne_kappa_edge b
  have hs : s.crossings ≠ [] := by
    intro h0
    exact absurd b.1.2 (by simp [h0])
  have hex : ∀ a < (regionRun es' emptyPicture RegionState.init).fresh,
      ∃ d : Fin s.crossings.length × ZMod 4,
        (regionRun es' emptyPicture RegionState.init).kappa d =
          (regionRun es' emptyPicture RegionState.init).name a := by
    intro a ha
    obtain ⟨d, hd⟩ := hreachf.exists_kappa_eq hs (hfresh ▸ ha)
    exact ⟨d, by rw [← hK, hd, hname]⟩
  have hcl : (regionRun es' emptyPicture RegionState.init).corners.length =
      s.crossings.length := by
    rw [← hcorners]
    exact hreachf.length_corners
  have hrow : (regionRun es' emptyPicture RegionState.init).row.length = 3 := by
    rw [hreach.length_row, hlen]
  -- the cut regions
  have hsplit : es' ++ [SweepEvent.cap 0] =
      es'.take t ++ (es'.drop t ++ [SweepEvent.cap 0]) := by
    rw [← List.append_assoc, List.take_append_drop]
  have hfit' := hfit
  rw [hsplit, allFit_append] at hfit'
  have hdraw' := hdraw
  rw [hsplit, drawAll_append] at hdraw'
  have hcut := (reach_drawAll Reach.init (es'.take t) hfit'.1).kappa_of_strand
    (es'.drop t ++ [SweepEvent.cap 0]) hfit'.2 hdraw' hq b hb
  rw [← regionRun_append, ← hsplit, hK, hK, hname] at hcut
  -- every dart sees a numbered region
  have hwf := hreach.wf
  have hlt : ∀ d : Fin s.crossings.length × ZMod 4,
      ∃ a < (regionRun es' emptyPicture RegionState.init).fresh,
        (regionRun es' emptyPicture RegionState.init).kappa d =
          (regionRun es' emptyPicture RegionState.init).name a := by
    intro d
    refine ⟨(regionRun es' emptyPicture RegionState.init).corner d.1 d.2, ?_, rfl⟩
    unfold RegionState.corner
    rw [List.getD_eq_getElem _ _ (by rw [hcl]; exact d.1.2)]
    exact hwf.corners_lt _ (List.getElem_mem _) d.2
  refine Iff.trans ?_ ((card_corner_add_cut_eq_one_iff
    (regionRun es' emptyPicture RegionState.init).kappa
    (regionRun es' emptyPicture RegionState.init).name f b (s.edge b) hlt hex hne).trans ?_)
  · have hterm : ∀ a,
        (regionRun es' emptyPicture RegionState.init).tokens [false, false, false] a +
            (regionRun es' emptyPicture RegionState.init).marks (List.ofFn f) a +
            (regionRun es' emptyPicture RegionState.init).cutMarks
              [(regionRun (es'.take t) emptyPicture RegionState.init).row.getD q 0,
                (regionRun (es'.take t) emptyPicture RegionState.init).row.getD (q + 1) 0] a =
          (Finset.univ.filter fun c =>
              (regionRun es' emptyPicture RegionState.init).kappa (c, f c) =
                (regionRun es' emptyPicture RegionState.init).name a).card +
            ((if (regionRun es' emptyPicture RegionState.init).kappa b =
                (regionRun es' emptyPicture RegionState.init).name a then 1 else 0) +
              if (regionRun es' emptyPicture RegionState.init).kappa (s.edge b) =
                (regionRun es' emptyPicture RegionState.init).name a then 1 else 0) := by
      intro a
      have htok : (regionRun es' emptyPicture RegionState.init).tokens
          [false, false, false] a = 0 := by
        unfold RegionState.tokens
        rw [List.countP_eq_zero]
        intro x hx
        have hx2 := (List.of_mem_zip hx).2
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx2
        simp [hx2]
      have hmarks : (regionRun es' emptyPicture RegionState.init).marks (List.ofFn f) a =
          (Finset.univ.filter fun c =>
            (regionRun es' emptyPicture RegionState.init).kappa (c, f c) =
              (regionRun es' emptyPicture RegionState.init).name a).card := by
        unfold RegionState.marks
        rw [countP_zip_ofFn _ hcl]
        congr 1
        ext c
        simp [RegionState.kappa, RegionState.corner, hcl]
      have hcuts : (regionRun es' emptyPicture RegionState.init).cutMarks
            [(regionRun (es'.take t) emptyPicture RegionState.init).row.getD q 0,
              (regionRun (es'.take t) emptyPicture RegionState.init).row.getD (q + 1) 0] a =
          (if (regionRun es' emptyPicture RegionState.init).kappa b =
              (regionRun es' emptyPicture RegionState.init).name a then 1 else 0) +
            if (regionRun es' emptyPicture RegionState.init).kappa (s.edge b) =
              (regionRun es' emptyPicture RegionState.init).name a then 1 else 0 := by
        unfold RegionState.cutMarks
        simp only [List.countP_cons, List.countP_nil, zero_add, decide_eq_true_eq]
        rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, add_comm]
        · rw [h1, h2]
      rw [htok, hmarks, hcuts, zero_add]
    constructor
    · intro h a ha
      rw [← hterm]
      exact h.2.2 a ha
    · intro h
      exact ⟨by rw [hrow]; rfl, by rw [List.length_ofFn, hcl], fun a ha => by
        rw [hterm]
        exact h a ha⟩
  · unfold LinkPoly.IsPotentialState
    constructor
    · rintro ⟨hA, hB, hC⟩
      exact ⟨fun c => ⟨fun h => (hA c).1 ((hSF _ _).1 h), fun h => (hA c).2 ((hSF _ _).1 h)⟩,
        fun c c' h => hB c c' ((hSF _ _).1 h),
        fun d => (hC d).imp (hSF _ _).2
          (Or.imp (hSF _ _).2 fun ⟨c, hc⟩ => ⟨c, (hSF _ _).2 hc⟩)⟩
    · rintro ⟨hA, hB, hC⟩
      exact ⟨fun c => ⟨fun h => (hA c).1 ((hSF _ _).2 h), fun h => (hA c).2 ((hSF _ _).2 h)⟩,
        fun c c' h => hB c c' ((hSF _ _).2 h),
        fun d => (hC d).imp (hSF _ _).1
          (Or.imp (hSF _ _).1 fun ⟨c, hc⟩ => ⟨c, (hSF _ _).1 hc⟩)⟩

end RibbonDiagramB
