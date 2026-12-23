import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CircleCrossings
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CircleFamilies
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CrossingBands
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandledSphere
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.MeridianSystem
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Presentation
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceHandles
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.UpperBands
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.UpperSystems
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Word
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryComponents

/-!
# The surgery diagram of a closed oriented three-manifold

A connected closed oriented three-manifold is presented by the blackboard framed closure of a braid
word, and surgery on it has a diagram on the surface with a handle at each letter: the meridians of
the handles, and the components with the circles of the pieces, read the code of surgery.

## Main results

* `Canon.SurgeryDiagram.exists_codeDiagram_of_word`: the diagram of surgery on a word;
* `Canon.SurgeryDiagram.exists_surgeryCodeDiagram`: every connected manifold has one.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SurgeryDiagram

open BraidSurgery (colourAt overPos flow tunnel EveryStrandOver)

variable {n m : ℕ} (w : BraidWord (n + 1))

/-- The diagram of surgery on a closed braid word whose colours are its components. -/
theorem exists_codeDiagram_of_word [NeZero w.length] (c : Fin (n + 1) → Fin m)
    (hc : BraidWord.topColours c (codeWord w) = c)
    (hcyc : ∀ x y : BraidSurgery.Place (codeWord w),
      colourAt (codeWord w) c x = colourAt (codeWord w) c y → (flow (codeWord w)).SameCycle x y)
    (hover : ∀ l, ∃ t, colourAt (codeWord w) c (t, overPos (codeWord w) t) = l)
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (hN : ∀ (C : (surfaceFunction w).LevelCollar)
      (b : Fin m → SignedBand (surfaceFunction w).ZeroSet)
      (hb : Pairwise (Disjoint on fun i => range (b i).band)) (x : Fin m → BraidSurgery.Place
        (codeWord w)) (hx : ∀ l, x l ∈ (flow (codeWord w)).support) (t₀ : Fin m → ℝ),
      (∀ l, colourAt (codeWord w) c (x l) = l) →
      (∀ l s, (b l).band (s, 0) = componentCurve w (x l) (hx l) (s + t₀ l)) →
      (surfaceLink C.layerCollar b hb).IsSurgeryPresentation N.orientation) :
    Nonempty (CodeDiagram N (BraidSurgery.code (codeWord w) c) (codeWord w).length) := by
  classical
  have hover' : ∀ l, ∃ x : BraidSurgery.Place (codeWord w),
      colourAt (codeWord w) c x = l ∧ x.2 = overPos (codeWord w) x.1 := fun l =>
    (hover l).elim fun t ht => ⟨_, ht, rfl⟩
  choose σ hσ using hover
  have hσi := BraidSurgery.injective_chosenTunnel hσ
  have hT : EveryStrandOver (codeWord w) := BraidSurgery.everyStrandOver hcyc hover'
  obtain ⟨C⟩ := (surfaceFunction w).nonempty_levelCollar (isBounded_surfaceFun_zeroSet w)
  obtain ⟨o, ho⟩ := C.exists_orientation
  set D := handledSphere w
  have hD : ∀ t, D.handle t = handlePoint w t := fun _ => rfl
  have hbdd := isBounded_lowSide w
  have hμ := isCutSystem_meridianCurve hD o
  have hμR := meetsOnce_meridianCurve_rim hD
  have hμR' := fun i j (h : i ≠ j) => disjoint_meridianCurve_rim hD h
  have hrim : ∀ t s, RegularFunction.incl (D.rim t s) =
      handlePoint w t (rimDisc (RegularFunction.unitLoop s)) := fun _ _ => rfl
  set rimVertex := D.rimVertex o
  obtain ⟨tA, tB, hcode⟩ := exists_isCrossingCode w c hcyc hover' hc ho
  set x := componentStart w c hover'
  set hx := componentStart_mem_support w c hcyc hover'
  have hxc : ∀ l, colourAt (codeWord w) c (x l) = l := colourAt_componentStart w c hover'
  set K := fun l => componentCurve w (x l) (hx l) with hK
  set P := pieceCurve w with hP
  have hPR : ∀ i j, Disjoint (P i).range (D.rim j).range := fun i j =>
    disjoint_pieceCurve_of_pos w i fun s => by
      rw [hrim]
      exact handlePoint_rimDisc_pos w j (norm_unitLoop s).le
  have hPd : Pairwise fun i j => Disjoint (P i).range (P j).range := fun i j h =>
    disjoint_pieceCurve w h
  have hdiff : ∀ l y, colourAt (codeWord w) c y ≠ l → ¬(flow (codeWord w)).SameCycle (x l) y :=
    fun l y h hsame => h (by rw [← BraidSurgery.colourAt_eq_of_sameCycle hc hsame, hxc])
  have hKd : Pairwise fun i j => Disjoint (K i).range (K j).range := fun i j h =>
    disjoint_componentCurves w (hx i) (hx j) (hdiff i (x j) (by rw [hxc]; exact h.symm))
  have hKP : ∀ l i, Disjoint (K l).range (P i).range := fun l i =>
    disjoint_componentCurve_pieceCurve w (hx l) i
  have hKR : ∀ l, (K l).MeetsOnce (D.rim (σ l)) := fun l =>
    meetsOnce_componentCurve w (hx l) (hrim (σ l)) (hcyc _ _ ((hxc l).trans (hσ l).symm))
  have hKR' : ∀ l l', l ≠ l' → Disjoint (K l).range (D.rim (σ l')).range := fun l l' h =>
    disjoint_componentCurve w (hx l) (hrim (σ l'))
      (hdiff l _ ((hσ l').trans_ne h.symm))
  have htr := isTransverse_upperCircle w c hcyc hover'
  obtain ⟨X, hXσ, hXP⟩ := BraidSurgery.exists_rimSystem hc hcyc hσ rimVertex hT hcode htr hPd
    (D.isCutSystem_rim o).1 hPR hμR hμR'
  obtain ⟨Y, e, hYe, hYσ, hYP⟩ := BraidSurgery.exists_upperSystem hc hcyc hσ rimVertex hT hcode
    htr hPd hKd hKP hPR hKR hKR'
  obtain ⟨e₁, he₁, hrim₁, hpre₁, hball₁⟩ := C.exists_slabs_high hbdd o X fun i => by
    by_cases hi : i ∈ range σ
    · rw [hXσ i hi]
      exact exists_disc_rim w i
    · rw [hXP i hi]
      exact exists_disc_pieceCurve w i
  obtain ⟨e₀, he₀, hrim₀, hball₀⟩ := C.exists_slabs_low hbdd o
    (CutVertex.ofCutSystem o rimVertex hμ) (exists_disc_meridianCurve w)
  obtain ⟨b, t₀, η, ρ, e₂, hcore, hb, he₂, hone, hrim₂, hη, hρ, happly, hmeet⟩ :=
    exists_crossingBands o C.layerCollar he₁ hball₁ hrim₁
      X.isCutSystem.2.isPreconnected hσi (γ := K) hKd
      (fun l j hj => by
        by_cases h : j ∈ range σ
        · obtain ⟨l', rfl⟩ := h
          rw [hXσ _ (mem_range_self l')]
          exact hKR' l l' fun e => hj (congrArg σ e.symm)
        · rw [hXP j h]
          exact hKP l j)
      (fun l => by rw [hXσ _ (mem_range_self l)]; exact (hKR l).1)
      fun l => by rw [hXσ _ (mem_range_self l)]; exact (hKR l).2
  have hr : CrossesRims C.layerCollar b e₂ σ := CrossesRims.ofClauses hη ρ hρ happly hmeet
  exact exists_codeDiagram_of_surgeredSide
    (F := { carrier := (surfaceFunction w).ZeroSet, orientation := o }) ho
    (hN C b hb x hx t₀ hxc hcore) C.sphereCollar_mem_high_iff (C.isOpen_high_sdiff_middle hbdd)
    (CutVertex.ofCutSystem o rimVertex hμ) he₀ hball₀ hrim₀ he₂ hone hσi hr Y
    (fun l => by
      rw [hYσ]
      exact Subset.antisymm (fun _ ⟨s, h⟩ => ⟨s - t₀ l, (hcore l _).trans (by simpa using h)⟩)
        fun _ ⟨s, h⟩ => ⟨s + t₀ l, (hcore l s).symm.trans h⟩)
    (fun j hj => by rw [hrim₂ j hj, hYP j hj, hXP j hj]) (disjoint_meridianCurve w)
    (fun i j h => by
      induction i using Fin.addCases with
      | left l =>
        induction j using Fin.addCases with
        | left l' => simpa [upperCircle] using hKd fun e => h (congrArg _ e)
        | right t => simpa [upperCircle] using hKP l t
      | right t =>
        induction j using Fin.addCases with
        | left l' => simpa [upperCircle] using (hKP l' t).symm
        | right t' => simpa [upperCircle] using hPd fun e => h (congrArg _ e))
    (fun i j => htr i j) hcode (lowerIndex := id) (fun _ => rfl) (upperIndex := e) hYe

/-- **A connected closed oriented manifold has a surgery diagram.** It is homeomorphic, orientation
preserved, to surgery on the blackboard framed closure of a braid word whose sliced form, in the
colours of the components, has a diagram read by the code of surgery, with a handle at each
letter. -/
theorem exists_surgeryCodeDiagram (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ (n : ℕ) (w v : BraidWord (n + 1)) (hg : w.closedLink.IsGeneric)
      (c : Fin (n + 1) → Fin (w.closedLink.blackboard hg.immersed).numComponents)
      (hc : BraidWord.topColours c v = c) (N : ClosedOrientedManifold 3),
      0 < n ∧ v = w.map (Prod.map Fin.rev _root_.id) ∧ c = w.componentAt ∘ Fin.rev ∧
      (w.closedLink.blackboard hg.immersed).IsSurgeryPresentation N.orientation ∧
      AreOrientedHomeomorphic M.orientation N.orientation ∧
      BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) (w.closedLink.blackboard hg.immersed)
        w.componentAt ∧
      (SlicedTangle.closeUp (BraidWord.cutClosure
        (Coupon := SlicedTangle.NoCoupon (Fin (w.closedLink.blackboard hg.immersed).numComponents))
        c v hc)).IsNumberedDiagram ∧
      (∀ p q, c p = c q ↔ (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle p.rev q.rev) ∧
      (∀ i, ∃ t, colourAt v c (t, overPos v t) = i) ∧
      (∀ q, ∃ t : Fin v.length, (flow v)^[t] (⟨0, t.pos⟩, q) = (t, BraidSurgery.underPos v t)) ∧
      ConnectedSpace N.carrier ∧ Nonempty (CodeDiagram N (BraidSurgery.code v c) v.length) := by
  obtain ⟨n, w, v, hg, c, hc, N, hn, rfl, hcw, hN, hMN, hlab, hnum, hcyc, hover, hunder⟩ :=
    exists_surgeryWord M
  have hconn : ConnectedSpace N.carrier := by
    obtain ⟨f, -⟩ := hMN
    exact f.surjective.connectedSpace f.continuous
  have : NeZero w.length := ⟨fun h => by
    obtain ⟨t, -⟩ := hover (c 0)
    simpa [h] using t.pos⟩
  refine ⟨n, w, _, hg, c, hc, N, hn, rfl, hcw, hN, hMN, hlab, hnum, hcyc, hover, hunder, hconn,
    exists_codeDiagram_of_word w c hc ?_ hover fun C b hb x hx t₀ hxc hcore =>
      isSurgeryPresentation_surfaceLink w hg.immersed hc hcw C hx hxc hcore hb hN⟩
  subst hcw
  exact BraidSurgery.sameCycle_of_colourAt_eq rfl hc fun p q h => by
    simpa using (hcyc p.rev q.rev).1 (by simpa using h)

end Canon.SurgeryDiagram
