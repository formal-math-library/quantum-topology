import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Group
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves
import Canon.Other.Proofs.Lemmas.Knot.Framing.HomotopicNumber
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidedSlide

/-!
# A slide at a letter of a closed word

Kirby equivalent links that present the classes of two labelled braids give equal classes. A slide
at a crossing of two components of a closed word is drawn by the block cable without one letter of
the grid of that crossing, so these two braids, with the framing numbers changed by the slide, have
one class.

## Main results

* `Canon.BraidGroup.closureClass_eq_of_isKirbyEquivalent`
* `Canon.BraidWord.exists_closureClass_slide`: the slide at a letter.
-/

noncomputable section

open Filter Function
open scoped Topology

namespace Canon

open CableFormula BraidGroup BraidWord

namespace BraidGroup

variable {n m : ℕ} {β : BraidGroup n} {β' : BraidGroup m} {φ : Fin n → ℤ} {φ' : Fin m → ℤ}
  {c : HomologySphereClass} {L L' : Link}
  {ν v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
  {hν : ∀ i, IsFraming (L.curve i) (ν i)} {hv : ∀ i, IsFraming (L.curve i) (v i)}
  {f : Fin n → Fin L.numComponents}
  {ν' v' : Fin L'.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
  {hν' : ∀ i, IsFraming (L'.curve i) (ν' i)} {hv' : ∀ i, IsFraming (L'.curve i) (v' i)}
  {f' : Fin m → Fin L'.numComponents}

/-- Every closure of a braid with the numbers of a class presents the class. -/
theorem IsClosureClass.exists_presentation (h : IsClosureClass β φ c)
    (hl : β.IsLabelledClosure ⟨L, ν, hν⟩ f)
    (hn : ∀ p, SpatialFramedLink.framingNumber ⟨L, v, hv⟩ (f p) = φ p) :
    ∃ M : OrientedHomologySphere,
      SpatialFramedLink.IsSurgeryPresentation ⟨L, v, hv⟩ M.orientation ∧ M.toClass = c := by
  obtain ⟨L₀, ν₀, hν₀, v₀, hv₀, f₀, M, hc, hφ, hM, hMc⟩ := h
  obtain ⟨e, ψ, k, hk, he⟩ := hc.isIsotopicMatching hl
  have hiso : SpatialFramedLink.IsIsotopic ⟨L₀, v₀, hv₀⟩ ⟨L, v, hv⟩ :=
    ⟨e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨L₀, v₀, hv₀⟩)
      (G := ⟨L, v, hv⟩) e ψ k hk fun i => by
        obtain ⟨p, rfl⟩ := hc.surjective i
        rw [he p, hn, hφ]⟩
  exact ⟨M, hM.of_isIsotopicUnoriented hiso.symm.isIsotopicUnoriented, hMc⟩

/-- Kirby equivalent presentations give one class. -/
theorem closureClass_eq_of_isKirbyEquivalent (hl : β.IsLabelledClosure ⟨L, ν, hν⟩ f)
    (hn : ∀ p, SpatialFramedLink.framingNumber ⟨L, v, hv⟩ (f p) = φ p)
    (hl' : β'.IsLabelledClosure ⟨L', ν', hν'⟩ f')
    (hn' : ∀ p, SpatialFramedLink.framingNumber ⟨L', v', hv'⟩ (f' p) = φ' p)
    (hK : SpatialFramedLink.IsKirbyEquivalent ⟨L, v, hv⟩ ⟨L', v', hv'⟩) :
    closureClass β φ = closureClass β' φ' := by
  refine closureClass_congr fun c => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨M, hM, hc⟩ := h.exists_presentation hl hn
    obtain ⟨N, hN, hNc⟩ := exists_toClass_eq (G := ⟨L', v', hv'⟩) hM fun X hM hX =>
      hK.areOrientedHomeomorphic hM hX
    exact ⟨L', ν', hν', v', hv', f', N, hl', hn', hN, hNc.trans hc⟩
  · obtain ⟨M, hM, hc⟩ := h.exists_presentation hl' hn'
    obtain ⟨N, hN, hNc⟩ := exists_toClass_eq (G := ⟨L, v, hv⟩) hM fun X hM hX =>
      SpatialFramedLink.IsKirbyEquivalent.areOrientedHomeomorphic (.symm _ _ hK) hM hX
    exact ⟨L, ν, hν, v, hv, f, N, hl, hn, hN, hNc.trans hc⟩

end BraidGroup

namespace SpatialFramedLink

variable {F B : SpatialFramedLink} {i j : Fin F.numComponents} {p : ℝ × ℝ}

/-- A slide at a site is a handle slide. -/
theorem IsSlideAt.isHandleSlide (h : F.IsSlideAt i j p B) : F.IsHandleSlide B := by
  obtain ⟨ε, hε⟩ := h.exists
  obtain ⟨κ, B', e, hB, hband⟩ := hε.exists
  exact ⟨F, B', isIsotopicUnoriented_refl F, ⟨e, i, j, ε, _, hband⟩, hB.symm⟩

end SpatialFramedLink

namespace BraidWord

variable {n : ℕ} {κ : Type*}

/-- The framing number of a component of a labelled closure counts its crossings with itself. -/
theorem _root_.Canon.BraidGroup.IsLabelledClosure.framingNumber_eq_crossingCount
    {β : BraidGroup n} {F : SpatialFramedLink} {f : Fin n → Fin F.numComponents}
    (h : IsLabelledClosure β F f) (k : Fin F.numComponents) :
    F.framingNumber k = crossingCount β f s(k, k) := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  rw [h.framingNumber_eq_crossingLabelSum k, crossingCount_ofWord, crossingLabelSum_eq_sum,
    crossingLabelSum_eq_sum]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  simp only [comp_apply, pairIndicator, Sym2.eq_iff, or_self]
  split_ifs <;> simp_all

open Classical in
/-- **A slide at a letter.** At a positive letter of two components of a closed word the upper one,
through the top position `R`, slides over the lower one, through `T` with the number of its own
crossings: the block cable with two strands for `T`, without one letter of the grid, has the class
of the word. The copies marked by `col` keep the number of `T`, the others join `R`, which gains
the number of `T` and twice the linking number. -/
theorem exists_closureClass_slide (w : BraidWord n) (c₀ : Fin w.length)
    (T R : Fin n) (hT : topOf w c₀ (left (w.get c₀).1) = T)
    (hR : topOf w c₀ (right (w.get c₀).1) = R)
    (a : Fin n → ℤ) (hTT : crossingCount (ofWord w) w.componentAt
      s(w.componentAt T, w.componentAt T) = a T)
    (l : ℤ) (hRT : crossingCount (ofWord w) w.componentAt
      s(w.componentAt R, w.componentAt T) = 2 * l)
    (hdrawn : ∃ (F B : SpatialFramedLink) (i j : Fin F.numComponents) (p : ℝ × ℝ) (r : ℝ)
      (hs : F.CrossingSite i j p r) (W : w.closureDiagram.Drawing F.toLink)
      (f : Fin n → Fin F.numComponents),
      AreFramingsHomotopic (F.curve j) (F.framing j) (blackboardField (F.curve j)) ∧
      w.LabelsPositions F.toLink W.strand f ∧ SameParam (W.strand (c₀, true)) (i, hs.upper) ∧
      (∀ q, f q ≠ j → F.framingNumber (f q) = a q) ∧ F.IsSlideAt i j p B)
    (ha : ∀ q, a (toPerm (ofWord w) q) = a q)
    (s : Fin n → ℕ) (hs : ∀ q, s q = if (toPerm (ofWord w)).SameCycle T q then 2 else 1) :
    ∃ c : ℕ, (blockLetters (w.take c₀) s).length ≤ c ∧
      c < (blockLetters (w.take c₀) s).length + 2 ∧
      ∀ M, ∑ q, s q = M → ∃ (col : Fin M → Bool) (ψ : Fin M → ℤ),
        (∀ P, col (toPerm (lettersValue M ((blockLetters w s).eraseIdx c)) P) = col P) ∧
        (∀ P, ψ (toPerm (lettersValue M ((blockLetters w s).eraseIdx c)) P) = ψ P) ∧
        (∃ P, col P = true) ∧
        (∀ P : Fin M, ∃ q, blockStart s q ≤ P ∧ (P : ℕ) < blockStart s q + s q ∧
          if (toPerm (ofWord w)).SameCycle T q then
            ψ P = if col P then a T else a R + (a T + 2 * l)
          else col P = false ∧
            ψ P = a q + if (toPerm (ofWord w)).SameCycle R q then a T + 2 * l else 0) ∧
        closureClass (ofWord w) a =
          closureClass (lettersValue M ((blockLetters w s).eraseIdx c)) ψ := by
  obtain ⟨F, B, i, j, p, r, hsite, W, f, hbb, hf, hc, hfn, hB⟩ := hdrawn
  have hcl : IsLabelledClosure (ofWord w) (F.toLink.blackboard W.generic.immersed) f :=
    ⟨w, rfl, F.toLink, W.generic, W.strand, Equiv.refl _, W.toVisits.isProjectionVia,
      hf, SpatialFramedLink.isIsotopicVia_refl _⟩
  obtain ⟨-, -, hfi, hfj⟩ := hsite.crossing_labels W hf hc
  rw [hR] at hfi
  rw [hT] at hfj
  have hiff : ∀ q, f q = j ↔ (toPerm (ofWord w)).SameCycle T q := fun q => by
    rw [← hfj, eq_comm]; exact hcl.apply_eq_iff T q
  have hiffR : ∀ q, f q = i ↔ (toPerm (ofWord w)).SameCycle R q := fun q => by
    rw [← hfi, eq_comm]; exact hcl.apply_eq_iff R q
  -- the counts in the labels of the drawing
  obtain ⟨e, he, hinj⟩ : ∃ e : Fin w.closedLink.numComponents → Fin F.numComponents,
      (∀ q, e (w.componentAt q) = f q) ∧ Injective e := by
    have key : ∀ q, f (surjInv w.componentAt_surjective (w.componentAt q)) = f q := fun q =>
      (hcl.apply_eq_iff _ _).2 ((w.componentAt_eq_iff _ _).1 (surjInv_eq _ _))
    refine ⟨fun x => f (surjInv w.componentAt_surjective x), key, fun x y hxy => ?_⟩
    obtain ⟨x, rfl⟩ := w.componentAt_surjective x
    obtain ⟨y, rfl⟩ := w.componentAt_surjective y
    simp only [key] at hxy
    exact (w.componentAt_eq_iff _ _).2 ((hcl.apply_eq_iff _ _).1 hxy)
  have hcount : ∀ x y, crossingCount (ofWord w) f s(f x, f y) =
      crossingCount (ofWord w) w.componentAt s(w.componentAt x, w.componentAt y) := fun x y => by
    rw [← crossingCount_comp (ofWord w) w.componentAt hinj, Sym2.map_mk, he, he,
      show e ∘ w.componentAt = f from funext he]
  have hjn : F.framingNumber j = a T := by
    rw [SpatialFramedLink.framingNumber_eq_of_areFramingsHomotopic (G := F.toLink)
      (hw := fun k => (F.toLink.blackboard W.generic.immersed).isFraming k) hbb]
    refine (hcl.framingNumber_eq_crossingCount j).trans ?_
    rw [← hTT, ← hfj]
    exact hcount T T
  have hlk : F.linkingMatrix i j = l := by
    have h := hcl.crossingCount_eq hsite.ne
    have h' : crossingCount (ofWord w) f s(i, j) = 2 * l := by
      rw [← hRT, ← hfi, ← hfj]
      exact hcount R T
    have h2 := mul_left_cancel₀ two_ne_zero (h'.symm.trans h)
    rw [SpatialFramedLink.linkingMatrix, dif_neg hsite.ne]
    exact ((h2.trans (dif_neg hsite.ne))).symm
  have hfa : ∀ q, F.framingNumber (f q) = a q := fun q => by
    by_cases hq : f q = j
    · rw [hq, hjn]
      exact apply_eq_of_sameCycle ha ((hiff q).1 hq)
    · exact hfn q hq
  -- the slide
  obtain ⟨C, c, g, φ, hφ, hc1, hc2, hC, ⟨χ, hχ, hχj, hval⟩, hiso⟩ :=
    hsite.exists_componentEquiv_blockCable_of_isSlideAt hbb W hf hc hB
  obtain ⟨k, hk⟩ : ∃ k, (c : ℕ) = k := ⟨_, rfl⟩
  rw [hk] at hc1 hc2 hC
  let s' : Fin n → ℕ := fun q => if f q = j then 2 else 1
  have hK : F.IsKirbyEquivalent ⟨C.toLink, φ, hφ⟩ := by
    obtain ⟨A, B', hA, hAB, hB'⟩ := hB.isHandleSlide
    exact .rel _ _ (.inr (.inr (.inr ⟨A, B', hA, hAB, hB'.trans hiso.symm⟩)))
  have hss : s' = s := funext fun q => (if_congr (hiff q) rfl rfl).trans (hs q).symm
  set L := (blockLetters w s').eraseIdx k with hL
  replace hC : IsLabelledClosure (lettersValue (∑ q, s' q) L) C g := by
    rw [hL, ← ofWord_toWord fun x hx =>
        add_two_le_of_mem_blockLetters (List.mem_of_mem_eraseIdx hx),
      toWord_eraseIdx fun _ => add_two_le_of_mem_blockLetters]
    exact hC
  set num : Fin C.numComponents → ℤ := fun k =>
    SpatialFramedLink.framingNumber ⟨C.toLink, φ, hφ⟩ k
  have hnum : ∀ q, num (χ (f q)) =
      a q + if (toPerm (ofWord w)).SameCycle R q then a T + 2 * l else 0 := fun q => by
    refine (hval (f q)).2.trans ?_
    rw [hfa, hjn, hlk]
    exact congrArg _ (if_congr (hiffR q) rfl rfl)
  have hnumj : num (χ j) = a T := by
    rw [← hfj, hnum, if_neg, add_zero]
    exact fun h => hsite.ne (((hiffR T).2 h).symm.trans hfj)
  have hnumi : num (χ i) = a R + (a T + 2 * l) := by
    rw [← hfi, hnum, if_pos (Equiv.Perm.SameCycle.refl _ _)]
  have key : ∀ M, ∑ q, s' q = M → ∃ g' : Fin M → Fin C.numComponents,
      IsLabelledClosure (lettersValue M L) C g' ∧ ∀ P : Fin M, ∃ q,
        blockStart s' q ≤ P ∧ (P : ℕ) < blockStart s' q + s' q ∧
          if f q = j then g' P = χ i ∨ g' P = χ j else g' P = χ (f q) := by
    rintro M rfl
    refine ⟨g, hC, fun P => ⟨(finSigmaFinEquiv.symm P).1, ?_, ?_, ?_⟩⟩
    · rw [eq_blockStart_add s' P]; omega
    · rw [eq_blockStart_add s' P]; omega
    · split_ifs with h
      exacts [hχj P h, hχ P h]
  refine ⟨k, hss ▸ hc1, hss ▸ hc2, fun M hM => ?_⟩
  obtain ⟨g', hg', hblock⟩ := key M (hss ▸ hM)
  rw [hL, hss] at hg'
  rw [hss] at hblock
  have hinv : ∀ P, g' (toPerm (lettersValue M ((blockLetters w s).eraseIdx k)) P) = g' P :=
    fun P => (hg'.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  refine ⟨fun P => decide (g' P = χ j), num ∘ g', fun P => by simp only [hinv],
    fun P => congrArg num (hinv P), ?_, fun P => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := hg'.surjective (χ j)
    exact ⟨P, decide_eq_true hP⟩
  · obtain ⟨q, h₁, h₂, h₃⟩ := hblock P
    refine ⟨q, h₁, h₂, ?_⟩
    by_cases hq : f q = j
    · rw [if_pos ((hiff q).1 hq)]
      rw [if_pos hq] at h₃
      rcases h₃ with h₃ | h₃ <;> simp [h₃, hnumj, hnumi, hsite.ne]
    · rw [if_neg (mt (hiff q).2 hq)]
      rw [if_neg hq] at h₃
      exact ⟨decide_eq_false (by rw [h₃]; exact fun h => hq (χ.injective h)),
        by rw [comp_apply, h₃, hnum]⟩
  · exact closureClass_eq_of_isKirbyEquivalent (L := F.toLink) hcl hfa hg'
      (hv' := hφ) (fun P => rfl) hK

end BraidWord

end Canon

end
