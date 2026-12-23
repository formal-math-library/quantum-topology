/-
A subcomplex of a triangulation becomes full after starring the faces that spoil fullness.
-/
import Canon.DefectTQFT.Proofs.PL.StarTriangulation

/-!
# Making a subcomplex full

Let `T` be a triangulation of a space `X` and `B` a subcomplex, whose open simplices make up a
subset `P` of `X`.  The faces outside `B` with all vertices in `B` are starred one at a time.  Each
starring keeps `B`, its points and `P`, adds a vertex outside `B`, and leaves fewer such faces, so
in the end `B` is a full subcomplex.  Nothing is asked of `X`.

## Main results

* `ShortProofs.TuraevViroExtended.exists_fullSubcomplex`
-/

open Set AbstractSimplicialComplex DefectTQFT

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {Bd : Set (Finset (Fin T.numVertices))} {f : Finset (Fin T.numVertices)}

/-- The subcomplex survives a starring at a face that it does not contain. -/
theorem image_castSucc_subset_starFaces (hsub : Bd ⊆ T.faces) (hf : f ∈ T.complex.faces)
    (h2 : 1 < f.card) (hfB : ∀ s ∈ Bd, ¬f ⊆ s) :
    (fun s => s.image Fin.castSucc) '' Bd ⊆ (starTriangulation T f hf h2).faces := by
  classical
  rintro _ ⟨s, hs, rfl⟩
  have hl : Fin.last T.numVertices ∉ s.image Fin.castSucc := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact Fin.castSucc_ne_last i hi
  have e : oldPart (s.image Fin.castSucc) = s :=
    Finset.image_injective (Fin.castSucc_injective _) (image_oldPart hl)
  refine (mem_starComplex (hf := hf) (h2 := h2)).2
    ⟨(T.nonempty_of_mem s (hsub hs)).image _, fun h => hfB s hs (h.trans_eq e), ?_⟩
  exact (if_neg hl).mpr ((congrArg (· ∈ Canon.Stellar.baseFaces T.complex) e).mpr
    (Or.inr (hsub hs)))

/-- A starring at a face that spoils fullness leaves fewer such faces. -/
theorem ncard_starSpoiling_lt (hspoil : (∀ a ∈ f, {a} ∈ Bd) ∧ f ∉ Bd) (hf : f ∈ T.complex.faces)
    (h2 : 1 < f.card) :
    {s | s ∈ (starTriangulation T f hf h2).faces ∧
        (∀ a ∈ s, {a} ∈ (fun s => s.image Fin.castSucc) '' Bd) ∧
          s ∉ (fun s => s.image Fin.castSucc) '' Bd}.ncard <
      {s | s ∈ T.faces ∧ (∀ a ∈ s, {a} ∈ Bd) ∧ s ∉ Bd}.ncard := by
  classical
  have hfin : {s | s ∈ T.faces ∧ (∀ a ∈ s, {a} ∈ Bd) ∧ s ∉ Bd}.Finite := Set.toFinite _
  refine lt_of_le_of_lt ?_ (Set.ncard_sdiff_singleton_lt_of_mem (a := f)
    ⟨hf, hspoil.1, hspoil.2⟩ hfin)
  have hlast : ∀ s ∈ {s | s ∈ (starTriangulation T f hf h2).faces ∧
      (∀ a ∈ s, {a} ∈ (fun s => s.image Fin.castSucc) '' Bd) ∧
        s ∉ (fun s => s.image Fin.castSucc) '' Bd}, Fin.last _ ∉ s := fun s hs hl => by
    obtain ⟨u, -, e⟩ := hs.2.1 _ hl
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      ((show u.image Fin.castSucc = {Fin.last _} from e).symm ▸ Finset.mem_singleton_self _)
    exact Fin.castSucc_ne_last i hi
  refine Set.ncard_le_ncard_of_injOn oldPart (fun s hs => ?_) (fun s hs s' hs' e => ?_)
    hfin.sdiff
  · have hl := hlast s hs
    obtain ⟨hne, hnot, hm⟩ := (mem_starComplex (hf := hf) (h2 := h2)).1 hs.1
    have hm' : oldPart s ∈ Canon.Stellar.baseFaces T.complex := (if_neg hl).mp hm
    refine ⟨⟨hm'.resolve_left ?_, fun a ha => ?_, fun h => hs.2.2 ⟨_, h, image_oldPart hl⟩⟩,
      fun h => hnot (Set.mem_singleton_iff.1 h).ge⟩
    · exact (Finset.image_nonempty.1 (show ((oldPart s).image Fin.castSucc).Nonempty by
        rwa [image_oldPart hl])).ne_empty
    · obtain ⟨u, hu, e⟩ := hs.2.1 _ (mem_oldPart.1 ha)
      exact Finset.image_injective (Fin.castSucc_injective _)
        (e.trans (Finset.image_singleton ..).symm) ▸ hu
  · rw [← image_oldPart (hlast s hs), ← image_oldPart (hlast s' hs'), e]

/-- After a starring outside the subcomplex its open simplices make up the same set. -/
theorem toHomeomorph_starTriangulation_mem_iff (hdown : ∀ s ∈ Bd, ∀ t ⊆ s, t.Nonempty → t ∈ Bd)
    {P : Set X} (hP : ∀ z : T.complex.stdRealization, T.toHomeomorph z ∈ P ↔
      Finset.univ.filter (fun i => (z : Fin T.numVertices → ℝ) i ≠ 0) ∈ Bd)
    (hf : f ∈ T.complex.faces) (h2 : 1 < f.card) (hfB : f ∉ Bd)
    (y : (starTriangulation T f hf h2).complex.stdRealization) :
    (starTriangulation T f hf h2).toHomeomorph y ∈ P ↔
      Finset.univ.filter (fun i =>
        (y : Fin (starTriangulation T f hf h2).numVertices → ℝ) i ≠ 0) ∈
        (fun s => s.image Fin.castSucc) '' Bd := by
  classical
  let w : Fin (T.numVertices + 1) → ℝ := y.1
  set S : Finset (Fin (T.numVertices + 1)) := Finset.univ.filter fun i => w i ≠ 0
  have hw : ∀ i, 0 ≤ w i := fun i => by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 y.2
    exact hs.1.1 i
  let z := starHomeomorph T.complex f hf h2 y
  have hz : ∀ i, (z : Fin T.numVertices → ℝ) i =
      w i.castSucc + if i ∈ f then w (Fin.last _) / f.card else 0 := fun _ => rfl
  refine (hP z).trans ?_
  show _ ↔ S ∈ _
  by_cases hl : Fin.last T.numVertices ∈ S
  · have hpos : 0 < w (Fin.last _) :=
      lt_of_le_of_ne (hw _) (Ne.symm (Finset.mem_filter.1 hl).2)
    refine iff_of_false (fun hb => hfB ?_) ?_
    · refine hdown _ hb _ (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩)
        (Finset.card_pos.1 (by omega))
      rw [hz, if_pos hi]
      exact (add_pos_of_nonneg_of_pos (hw _) (div_pos hpos (by positivity))).ne'
    · rintro ⟨r, -, e⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 e _).2 hl)
      exact Fin.castSucc_ne_last i hi
  · have h0 : w (Fin.last _) = 0 :=
      not_not.1 fun h => hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hsupp :
        Finset.univ.filter (fun i => (z : Fin T.numVertices → ℝ) i ≠ 0) = oldPart S := by
      ext i
      simp [hz, h0, oldPart, S]
    rw [hsupp]
    refine ⟨fun h => ⟨_, h, image_oldPart hl⟩, ?_⟩
    rintro ⟨r, hr, e⟩
    rwa [show oldPart S = r from Finset.image_injective (Fin.castSucc_injective _)
      ((image_oldPart hl).trans e.symm)]

/-- **A subcomplex becomes full.**  If the open simplices of the subcomplex `Bd` make up `P`, some
triangulation has the subcomplex, with its order and points, as a full subcomplex, and its open
simplices still make up `P`. -/
theorem exists_fullSubcomplex (T : TriangulationB X) (Bd : Set (Finset (Fin T.numVertices)))
    (hsub : Bd ⊆ T.faces) (hdown : ∀ s ∈ Bd, ∀ t ⊆ s, t.Nonempty → t ∈ Bd) (P : Set X)
    (hP : ∀ z : T.complex.stdRealization, T.toHomeomorph z ∈ P ↔
      Finset.univ.filter (fun i => (z : Fin T.numVertices → ℝ) i ≠ 0) ∈ Bd) :
    ∃ (T' : TriangulationB X) (ι : Fin T.numVertices → Fin T'.numVertices),
      StrictMono ι ∧ (∀ s ∈ Bd, s.image ι ∈ T'.faces) ∧
      (∀ s' ∈ T'.faces, (∀ a ∈ s', ∃ b, {b} ∈ Bd ∧ ι b = a) → ∃ s ∈ Bd, s.image ι = s') ∧
      (∀ z' : T'.complex.stdRealization, T'.toHomeomorph z' ∈ P ↔ ∃ s ∈ Bd,
        s.image ι = Finset.univ.filter (fun i => (z' : Fin T'.numVertices → ℝ) i ≠ 0)) ∧
      ∀ (z : T.complex.stdRealization) (z' : T'.complex.stdRealization),
        Finset.univ.filter (fun i => (z : Fin T.numVertices → ℝ) i ≠ 0) ∈ Bd →
        (∀ a, (z' : Fin T'.numVertices → ℝ) (ι a) = (z : Fin T.numVertices → ℝ) a) →
          T'.toHomeomorph z' = T.toHomeomorph z := by
  classical
  induction k : {s | s ∈ T.faces ∧ (∀ a ∈ s, {a} ∈ Bd) ∧ s ∉ Bd}.ncard
    using Nat.strong_induction_on generalizing T Bd with
  | _ n ih =>
  subst k
  rcases Set.eq_empty_or_nonempty {s | s ∈ T.faces ∧ (∀ a ∈ s, {a} ∈ Bd) ∧ s ∉ Bd} with
    hnone | ⟨f, hf, hfv, hfB⟩
  · refine ⟨T, id, strictMono_id, fun s hs => by simpa using hsub hs, fun s hs hv => ?_,
      fun z => ?_, fun z z' _ e => congrArg T.toHomeomorph (Subtype.ext (funext e))⟩
    · refine ⟨s, by_contra fun h => Set.eq_empty_iff_forall_notMem.1 hnone s
        ⟨hs, fun a ha => ?_, h⟩, Finset.image_id⟩
      obtain ⟨b, hb, rfl⟩ := hv a ha
      exact hb
    · simpa using hP z
  have h2 : 1 < f.card := by
    by_contra hc
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (not_lt.1 hc) (T.nonempty_of_mem f hf).card_pos)
    exact hfB (hfv a (Finset.mem_singleton_self a))
  have hfsub : ∀ s ∈ Bd, ¬f ⊆ s := fun s hs h =>
    hfB (hdown s hs f h (Finset.card_pos.1 (by omega)))
  have hsub₁ := image_castSucc_subset_starFaces hsub hf h2 hfsub
  have hdown₁ : ∀ s ∈ (fun s => s.image Fin.castSucc) '' Bd,
      ∀ t ⊆ s, t.Nonempty → t ∈ (fun s => s.image Fin.castSucc) '' Bd := by
    rintro _ ⟨s, hs, rfl⟩ t ht hne
    obtain ⟨u, hu, rfl⟩ := Finset.subset_image_iff.1 ht
    exact ⟨u, hdown s hs u (fun x hx => hu hx) (Finset.image_nonempty.1 hne), rfl⟩
  set T₁ := starTriangulation T f hf h2
  obtain ⟨T', ι, hι, hfaces, hfull, hPiff, hpts⟩ :=
    ih _ (ncard_starSpoiling_lt ⟨hfv, hfB⟩ hf h2) T₁ _ hsub₁ hdown₁
      (toHomeomorph_starTriangulation_mem_iff hdown hP hf h2 hfB) rfl
  have himg : ∀ s : Finset (Fin T.numVertices),
      (s.image Fin.castSucc).image ι = s.image (fun a => ι (Fin.castSucc a)) :=
    fun s => Finset.image_image
  refine ⟨T', fun a => ι (Fin.castSucc a), hι.comp Fin.strictMono_castSucc, fun s hs => ?_,
    fun s' hs' hv => ?_, fun z' => (hPiff z').trans ?_, fun z z' hz e => ?_⟩
  · rw [← himg]
    exact hfaces _ ⟨s, hs, rfl⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := hfull s' hs' fun a ha => by
      obtain ⟨b, hb, rfl⟩ := hv a ha
      exact ⟨b.castSucc, ⟨{b}, hb, Finset.image_singleton ..⟩, rfl⟩
    exact ⟨s, hs, (himg s).symm.trans e⟩
  · constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, e⟩
      exact ⟨s, hs, (himg s).symm.trans e⟩
    · rintro ⟨s, hs, e⟩
      exact ⟨_, ⟨s, hs, rfl⟩, (himg s).trans e⟩
  · let w : Fin (T.numVertices + 1) → ℝ := Fin.snoc (z : Fin T.numVertices → ℝ) 0
    set u := Finset.univ.filter fun i => (z : Fin T.numVertices → ℝ) i ≠ 0
    obtain ⟨r, -, hzr⟩ := mem_iUnion₂.1 z.2
    have hwu : w ∈ closedFace (u.image Fin.castSucc) := by
      refine ⟨⟨Fin.lastCases (by simp [w]) fun i => by simpa [w] using hzr.1.1 i,
        by rw [Fin.sum_univ_castSucc]; simpa [w] using hzr.1.2⟩, fun j hj => ?_⟩
      refine Fin.lastCases (motive := fun j => j ∉ u.image Fin.castSucc → w j = 0)
        (by simp [w]) (fun i hi => ?_) j hj
      simp only [w, Fin.snoc_castSucc]
      exact by_contra fun h' =>
        hi (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, h'⟩))
    let y : T₁.complex.stdRealization :=
      ⟨w, mem_iUnion₂.2 ⟨_, hsub₁ ⟨u, hz, rfl⟩, hwu⟩⟩
    have hsupp : Finset.univ.filter (fun j => w j ≠ 0) = u.image Fin.castSucc := by
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [w, Fin.castSucc_ne_last]
      · simp [w, u]
    have hy : T₁.toHomeomorph y = T.toHomeomorph z := by
      refine congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))
      show w i.castSucc + (if i ∈ f then w (Fin.last _) / f.card else 0) = _
      simp [w]
    rw [← hy]
    refine hpts y z' (hsupp.symm ▸ ⟨u, hz, rfl⟩) fun j => ?_
    -- the weight of the new vertex vanishes
    obtain ⟨t, -, hzt⟩ := mem_iUnion₂.1 z'.2
    refine Fin.lastCases ?_ (fun a => ?_) j
    · show _ = w (Fin.last _)
      rw [show w (Fin.last _) = 0 by simp [w]]
      refine le_antisymm ?_ (hzt.1.1 _)
      have hnot : ι (Fin.last _) ∉ Finset.univ.image fun a => ι (Fin.castSucc a) := fun h' => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h'
        exact Fin.castSucc_ne_last a (hι.injective ha)
      have hle := Finset.sum_le_univ_sum_of_nonneg
        (s := insert (ι (Fin.last _)) (Finset.univ.image fun a => ι (Fin.castSucc a)))
        (fun i => hzt.1.1 i)
      rw [Finset.sum_insert hnot, Finset.sum_image fun a _ b _ e' =>
        Fin.castSucc_injective _ (hι.injective e'), hzt.1.2] at hle
      simp only [e, hzr.1.2] at hle
      linarith
    · show _ = w a.castSucc
      simp [w, e a]

end ShortProofs.TuraevViroExtended

end
