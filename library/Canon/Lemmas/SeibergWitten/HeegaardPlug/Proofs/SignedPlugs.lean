/-
The integral numbers of discs in all plugs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FramedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.GeneratorData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LiftSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SameTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SignedCounts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SignedDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SignedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillSegments
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillSigns

/-!
# The signed numbers of discs in plugs

The monopoles in a plug with large fields are labelled by the generators of the diagram and their
numbers of short orbits. Their differential is a sum over the rigid discs of the diagram. Each disc
counts with its own sign, up to a change of the signs of the generators.

## Main result

* `SeibergWitten.HeegaardPlug.IsGenericDiagram.hasPlugCounts_int`: **the signed numbers of discs**
  in all plugs.
-/

open FarFloer.Signs Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set
open FloerTheory.TorsionNonvanishing FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Collars

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ δ₁ : ℝ}

/-- Narrower collars. -/
private theorem IsAligning.mono (hA : IsAligning F w A P ν ε δ δ₀) (h0 : 0 < δ₁) (h : δ₁ ≤ δ₀) :
    IsAligning F w A P ν ε δ δ₁ where
  __ := hA
  pos := h0
  isCollar j := (hA.isCollar j).mono h
  notMem j z hz := hA.notMem j z (hz.trans_le h)
  isSqueeze j :=
    { contDiffOn := (hA.isSqueeze j).contDiffOn.mono
        (prod_mono (fun _ hz => lt_of_lt_of_le hz h) subset_rfl)
      add_period := (hA.isSqueeze j).add_period
      im_pos := fun z t hz => (hA.isSqueeze j).im_pos z t (hz.trans_le h)
      mfderiv_apply := fun z t hz => (hA.isSqueeze j).mfderiv_apply z t (hz.trans_le h)
      exists_eq_exp := by
        obtain ⟨k, hk, h1⟩ := (hA.isSqueeze j).exists_eq_exp
        exact ⟨k, hk, fun z t hz => h1 z t (hz.trans_le h)⟩
      integral_eq := (hA.isSqueeze j).integral_eq }
  exists_eq_exp := by
    obtain ⟨k, hk, h1⟩ := hA.exists_eq_exp
    exact ⟨k, hk, fun j z t hz => h1 j z t (hz.trans_le h)⟩

/-- Narrow collars of curves of one family are disjoint. -/
private theorem IsAligning.exists_disjoint [T2Space S] (hA : IsAligning F w A P ν ε δ δ₀)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) : ∃ δ₁, IsAligning F w A P ν ε δ δ₁ ∧
      ∀ i j : Fin g ⊕ Fin g, i ≠ j → (zeroSign i : ℝ) = zeroSign j →
        Disjoint (P i '' {z | |z.im| < δ₁}) (P j '' {z | |z.im| < δ₁}) := by
  have h1 := eventually_pairwise_disjoint_collar (fun i => hA.isCollar (.inl i)) hw hA.pos
    (fun i => isCompact_range (hD.isCurveFamily_lower.continuous i)) hD.isCurveFamily_lower.disjoint
  have h2 := eventually_pairwise_disjoint_collar (fun i => hA.isCollar (.inr i)) hw hA.pos
    (fun i => isCompact_range (hD.isCurveFamily_upper.continuous i)) hD.isCurveFamily_upper.disjoint
  obtain ⟨δ₁, ⟨h1, h2⟩, hδ₁⟩ := ((h1.and h2).and (Ioo_mem_nhdsGT hA.pos)).exists
  refine ⟨δ₁, hA.mono hδ₁.1 hδ₁.2.le, fun i j hij hs => ?_⟩
  have h3 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases i with i | i <;> rcases j with j | j
  exacts [h1 fun h => hij (congrArg _ h), (h3 hs.symm).elim, (h3 hs).elim,
    h2 fun h => hij (congrArg _ h)]

end Collars

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {E : AnalyticDiagram o}

/-- **The signed numbers of discs** in all plugs. -/
theorem IsGenericDiagram.hasPlugCounts_int (hE : IsGenericDiagram E) {or : E.Orientations}
    (hor : IsCoordinateOrientation or) (he : IsEvenPair E.lower E.upper) :
    HasPlugCounts or s ℤ := by
  intro c T L thin F w A P ν ε δ δ₀ a x' m hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx
    ha hm hm1 hmc
  have := AnalyticBridge.finite_generator E
  have hfin (x y : E.spinGenerators s) (n : ℤ) := hE.finite_rigidDisc x y n
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : Nonempty E.Surface := ⟨E.basepoint⟩
  obtain ⟨δ₁, hA, hdis⟩ := hA.exists_disjoint hD hw
  obtain ⟨Ω⟩ := hE.nonempty_stripSigns hor hw hA.pos (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hdis
  have hlate := exists_holdsForStars_exists_labelledDatum (s := s) hE hD hz hF ht hcl hshort hwind
    hv hw hA hLT haL hx hx' hm hm1
  have hempty : HoldsForFineFields F w A P ν ε δ fun _ _ => ∀ _ : Empty, False :=
    .finite_forall nofun
  have hstep : HoldsForLabels F w A P ν ε δ a x' m fun _ _ _ _ _ _ d _ =>
      ∀ x k, d (x, k + 1) = d (x, k) + 2 :=
    ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => ⟨1, one_pos, 0, hempty.mono
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ => .of_forall fun _ _ _ _ _ => hd⟩⟩
  obtain h0 | h0 := isEmpty_or_nonempty (E.spinGenerators s)
  · refine (hlate.comp (b' := Sum.elim x' Empty.elim) nofun nofun).holdsForLabels
      (hempty.mono fun _ _ _ _ => ⟨nofun, nofun⟩) hstep fun _ _ _ _ _ _ _ _ _ _ _ =>
        .of_forall fun i => ?_
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun X₀ X _ _ => ⟨isEmptyElim, isEmptyElim,
      isEmptyElim, isEmptyElim, fun y _ => ⟨1, 1, fun _ => rfl, isEmptyElim, isEmptyElim,
        fun l => isEmptyElim l.1⟩⟩⟩
  -- finitely many labels
  let V := {l : E.spinGenerators s × ℕ // (F 0).action l.1.1.1 + l.2 ≤ a}
  have hV : Finite V := by
    refine ((finite_univ.prod (finite_Iic ⌊a⌋₊)).subset fun l (hl : _ ≤ a) =>
      ⟨trivial, Nat.le_floor ?_⟩).to_subtype
    linarith [hF.action_nonneg hD hv l.1.1 0]
  obtain ⟨σ, b, hσ, hb, hsum⟩ := exists_holdsForStars_hasCurveSum hE hD hz hF ht hcl hshort hpos
    hwind hv hw hA hLT haL hx hx' ha Ω hm hm1
  have hpage := exists_holdsForStars_hasSignedShifts hE hD hz hF ht hcl hshort hpos hwind hv hw hA Ω
    haL hLT hx hx' hm hm1
  obtain ⟨n₂, hlift⟩ := exists_holdsForStars_hasTurnSign hE hD hz hF ht hcl hshort hpos hwind hv hw
    hA hx' hLT haL hx ha hm hm1 hmc Ω he hb
    (fun x y i j hxy => (hsum x y i j hxy).imp fun _ h n₀ hn₀ => (h n₀ hn₀).mono
      fun h h1 h2 ρ hρ => ((h h1 h2).2 hρ).1)
    fun x => (hpage x).imp fun _ h n₀ hn₀ => (h n₀ hn₀).mono fun h => h.1
  choose n₃ hsum using fun p : {p : V × V // p.2.1.1 ≠ p.1.1.1} =>
    hsum p.1.2.1.1 p.1.1.1.1 p.1.2.1.2 p.1.1.1.2 p.2
  choose n₄ hpage using hpage
  obtain ⟨n₀, h2, h3, h4⟩ : ∃ n₀, n₂ ≤ n₀ ∧ (∀ p, n₃ p ≤ n₀) ∧ ∀ x, n₄ x ≤ n₀ := by
    obtain ⟨i, hi⟩ := Finite.exists_le n₃
    obtain ⟨j, hj⟩ := Finite.exists_le n₄
    exact ⟨max n₂ (max i j), le_max_left _ _, fun p => (hi p).trans (by simp),
      fun x => (hj x).trans (by simp)⟩
  replace hsum p := hsum p n₀ (h3 p)
  replace hpage x := hpage x n₀ (h4 x)
  replace hlift := hlift n₀ h2
  -- all still fields
  let I := Σ l m : V, RigidDisc l.1.1 m.1.1 (l.1.2 - m.1.2)
  let b' : E.spinGenerators s ⊕ I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ :=
    Sum.elim x' fun q => b q.2.2
  let y : E.spinGenerators s ⊕ I → E.spinGenerators s := Sum.elim id fun q => q.1.1.1
  have hy (j i) : P i (b' j i) ∈ SymmetricProductSpace.points (y j).1.1 := by
    cases j
    exacts [hx' _ i, (hb _).1 i]
  have hray (j) := (exists_holdsForStars_hasSegment hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT
    haL hx ha hm hm1 (hy j)).comp (b' := b') (fun _ => j) fun _ => rfl
  have hsig (j) := (exists_holdsForStars_hasSign hE hD hz hF ht hcl hshort hv hwind hw hA hx' hLT
    haL hx hm hm1 (hy j)).comp (b' := b') (fun _ => j) fun _ => rfl
  have hself (x) := (exists_holdsForStars_hasTurn_self hE hD hz hF ht hcl hshort hwind hv hw hA hx'
    hLT haL hx ha hm hm1 (hx' x)).comp (b' := b') (fun _ => .inl x) fun _ => rfl
  have hsum' (p : {p : V × V // p.2.1.1 ≠ p.1.1.1}) := (hsum p).comp (b' := b')
    (fun q => .inr ⟨p.1.1, p.1.2, q⟩) fun _ => rfl
  refine (((((HoldsForStars.finite_forall hray).and (.finite_forall hsig)).and
    (.finite_forall hself)).and ((hlate.comp (b' := b') Empty.elim fun j => j.elim).and
      (.finite_forall fun x => (hpage x).comp (b' := b') Empty.elim fun j => j.elim))).and
        ((hlift.comp (b' := b') .inr fun _ => rfl).and (.finite_forall hsum'))).holdsForLabels
          (hA.holds_isStill hD hw (x := fun q : I => q.1.1.1.1.1) (fun q =>
            ⟨q.1.1.1.1.2.2, q.1.1.1.1.2.1⟩) fun q => (hb q.2.2).1) hstep ?_
  intro n d H μ B sc η N Q r G₀ G G' N₀ d lab hdeg hlab
    ⟨⟨⟨⟨hray, hsig⟩, hself⟩, hlate, hpage⟩, hlift, hsum⟩ hd hN₀
  let D := Q.opposite.datum r
  have hact (x : E.spinGenerators s) : (F n).action x.1.1 = (F 0).action x.1.1 :=
    congrFun (hF.action_eq n) _
  obtain ⟨ρ, hρ⟩ := D.exists_isLimitLine
  obtain ⟨κ, hκ⟩ := SliceDatum.exists_isPathSign hρ
  obtain ⟨σ₀, e₀, e, he₀, hep, hed⟩ := hlift hρ hκ
  have : Finite {l : E.spinGenerators s × ℕ // (F n).action l.1.1.1 + l.2 ≤ a} := by
    rw [hF.action_eq n]
    exact hV
  obtain ⟨x₀⟩ := h0
  refine hasOfficialCounts_of_hasCurveSum (A := fun x : E.spinGenerators s => (F n).action x.1.1)
    (h := (F n).reducibleValue (A n) / 4 * r ^ 2) (σ := σ σ₀) (σ₀ := σ₀) (e := e) (ρ := ρ) (κ := κ)
    hE hN₀ hd hdeg (hlab x₀).choose_spec.isLabelling (fun x => ?_)
    (fun l hl _ hp hq => hlate l.1 l.2 hl hp hq) (fun x => hray (.inl x))
    (fun l hl r₁ hr₁ _ hq => hsig (.inl l.1) hρ hκ l.2 hl r₁ hr₁ _ hq.1)
    (fun l hl => hself l.1 hρ hκ l.2 hl)
    (fun x => ⟨_, (hpage x).2 hρ hκ σ₀ e₀ he₀, fun i hi => hep x i (hact x ▸ hi)⟩)
    (fun l l' h => ?_) (hσ σ₀) fun l l' hll hlt hl => ?_
  · have h1 := (hlab x).choose_spec.isTame 1
    rwa [one_smul, add_sub_cancel] at h1
  · have h1 := (F 0).lt_of_discCount_ne_zero hD hz or hshort h
    push_cast at h1
    show (F n).action l'.1.1.1 + l'.2 < (F n).action l.1.1.1 + l.2
    rw [hact, hact]
    linarith
  have hl0 : (F 0).action l.1.1.1 + l.2 ≤ a := hact l.1 ▸ hl
  have hlt0 : (F 0).action l'.1.1.1 + l'.2 < (F 0).action l.1.1.1 + l.2 := by
    rw [← hact, ← hact]
    exact hlt
  let v : V := ⟨l, hl0⟩
  let v' : V := ⟨l', hlt0.le.trans hl0⟩
  obtain ⟨h1, h2⟩ := hsum ⟨(v, v'), hll.symm⟩ hlt hl
  obtain ⟨r₁, hr₁, h3⟩ := (h2 hρ).2 hκ σ₀ e₀ he₀
  refine ⟨h1, fun q => r • (G' ⟨v, v', q⟩).field,
    fun q => e₀ (b q, l.2) * e₀ (x' l'.1, l'.2) * (e l * e l'), ⟨r₁, hr₁, ?_⟩,
    fun q => ⟨hed v v' q hll.symm hlt0, hray (.inr ⟨v, v', q⟩),
      fun r₁ hr₁ _ hq => hsig (.inr ⟨v, v', q⟩) hρ hκ l.2 hl r₁ hr₁ _ hq.1⟩⟩
  refine (congrArg (Q.opposite.HasCurveSum r _ _ _ _ _ _ _) (funext fun q => ?_)).mpr h3
  have h5 : (e l : ℤ) * e l = 1 := Int.units_coe_mul_self _
  have h6 : (e l' : ℤ) * e l' = 1 := Int.units_coe_mul_self _
  push_cast
  linear_combination (σ σ₀ l'.1 * q.sign or * e₀ (b q, l.2) * e₀ (x' l'.1, l'.2) : ℤ) *
    (e l' * e l' * h5 + h6)

end SeibergWitten.HeegaardPlug
