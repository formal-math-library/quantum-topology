import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.LinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SplitUnionKirby
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Residue
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SumDefs

/-!
# The Rokhlin residue of isotopic links and of split unions

An isotopy carries a witness of a residue along, and witnesses of two residues placed on the two
sides of a plane give one of their sum, as split unions of Kirby equivalent links are Kirby
equivalent and linking matrices and their signatures add.

## Main results

* `Canon.SpatialFramedLink.HasRokhlinResidue.of_isIsotopicVia`
* `Canon.SpatialFramedLink.HasRokhlinResidue.join`
* `Canon.SpatialFramedLink.IsFlat.of_isSplitUnion`
-/

noncomputable section

open Finset Function
open scoped ContDiff

namespace Canon.SpatialFramedLink

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F F' A B G : SpatialFramedLink}

/-- An isotopy of a link extends to every link of which it is a part. -/
theorem IsExtension.exists_of_isIsotopicVia {e : Fin F.numComponents ↪ Fin G.numComponents}
    (he : F.IsExtension G e) {π : Fin F.numComponents ≃ Fin F'.numComponents}
    (h : F.IsIsotopicVia F' π) :
    ∃ (G' : SpatialFramedLink) (q : Fin G.numComponents ≃ Fin G'.numComponents),
      G.IsIsotopicVia G' q ∧
        F'.IsExtension G' ((π.symm.toEmbedding.trans e).trans q.toEmbedding) := by
  classical
  obtain ⟨ψ, r, H, K⟩ := h
  set S := G.stage ψ 1
  let r' : Fin G.numComponents → CircleReparam := Function.extend e r fun _ => .id
  let c : Fin G.numComponents → ℝ → E3 :=
    Function.extend e (fun i => F'.curve (π i)) S.curve
  let v : Fin G.numComponents → ℝ → E3 :=
    Function.extend e (fun i => F'.framing (π i)) S.framing
  have hci : ∀ i, c (e i) = F'.curve (π i) := e.injective.extend_apply _ _
  have hco : ∀ j, (¬∃ i, e i = j) → c j = S.curve j := fun j hj => Function.extend_apply' _ _ _ hj
  have hvi : ∀ i, v (e i) = F'.framing (π i) := e.injective.extend_apply _ _
  have hvo : ∀ j, (¬∃ i, e i = j) → v j = S.framing j :=
    fun j hj => Function.extend_apply' _ _ _ hj
  have hri : ∀ i, r' (e i) = r i := e.injective.extend_apply _ _
  have hro : ∀ j, (¬∃ i, e i = j) → r' j = .id := fun j hj => Function.extend_apply' _ _ _ hj
  have hcS : ∀ j t, c j t = S.curve j ((r' j).symm.toFun t) := fun j t => by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hci, hri]
      show _ = ψ.toFun 1 (G.curve (e i) _)
      rw [(he i).1, H]
      exact congrArg _ ((r i).toFun_symm t).symm
    · rw [hco j hj, hro j hj]
      exact congrArg (S.curve j) ((CircleReparam.id).toFun_symm t).symm
  let G' : SpatialFramedLink :=
    { numComponents := G.numComponents
      curve := c
      smooth := fun j => by
        rw [funext (hcS j)]
        exact (S.smooth j).comp (r' j).symm.smooth
      periodic := fun j t => by
        rw [hcS, hcS, (r' j).symm.map_add_one]
        exact S.periodic j _
      deriv_ne_zero := fun j t => by
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [hci]
          exact F'.deriv_ne_zero _ t
        · rw [hco j hj]
          exact S.deriv_ne_zero j t
      eq_imp := fun i j s t e' => by
        rw [hcS, hcS] at e'
        obtain ⟨rfl, k, hk⟩ := S.eq_imp _ _ _ _ e'
        rw [← (r' i).symm.map_add_int] at hk
        exact ⟨rfl, k, (r' i).symm.strictMono.injective hk⟩
      framing := v
      isFraming := fun j => by
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [hci, hvi]
          exact F'.isFraming _
        · rw [hco j hj, hvo j hj]
          exact S.isFraming j }
  refine ⟨G', Equiv.refl _, ⟨ψ, r', fun j t => ?_, fun j => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · show ψ.toFun 1 (G.curve j t) = c j _
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hci, hri, (he i).1, H]
    · rw [hco j hj, hro j hj]
      rfl
  · show AreFramingsHomotopic (fun t => c j ((r' j).toFun t)) _ fun t => v j ((r' j).toFun t)
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hci, hvi, hri, (he i).1, (he i).2]
      exact K i
    · rw [hco j hj, hvo j hj, hro j hj]
      exact (S.isFraming j).homotopic_refl
  · show c (e (π.symm i)) = _
    rw [hci, Equiv.apply_symm_apply]
  · show v (e (π.symm i)) = _
    rw [hvi, Equiv.apply_symm_apply]

/-- An isotopy through a matching keeps the signature. -/
theorem IsIsotopicVia.signature_eq {π : Fin F.numComponents ≃ Fin F'.numComponents}
    (h : F.IsIsotopicVia F' π) :
    IntegralForm.signature F'.linkingMatrix = IntegralForm.signature F.linkingMatrix := by
  rw [← IntegralForm.signature_submatrix_equiv π]
  exact congrArg _ (Matrix.ext h.linkingMatrix_eq)

/-- A residue of a characteristic sublink goes along an isotopy. -/
theorem HasRokhlinResidue.of_isIsotopicVia {π : Fin F.numComponents ≃ Fin F'.numComponents}
    {C : Finset (Fin F.numComponents)} {m : ZMod 16} (hr : F.HasRokhlinResidue C m)
    (h : F.IsIsotopicVia F' π) : F'.HasRokhlinResidue (C.map π.toEmbedding) m := by
  obtain ⟨G, E, e, he, hC, hdet, hE, hK, rfl⟩ := hr
  obtain ⟨G', q, hq, he'⟩ := he.exists_of_isIsotopicVia h
  refine ⟨G', E, _, he', fun a => ?_, ?_, hE,
    .trans _ _ _ (.symm _ _ (.rel _ _ (.inl (IsIsotopic.isIsotopicUnoriented ⟨q, hq⟩)))) hK, ?_⟩
  · obtain ⟨b, rfl⟩ := q.surjective a
    simp only [Finset.sum_map, Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, hq.linkingMatrix_eq]
    exact (Finset.sum_map C e fun j => (G.linkingMatrix b j : ZMod 2)).symm.trans (hC b)
  · rw [← Matrix.det_submatrix_equiv_self q]
    rwa [show G'.linkingMatrix.submatrix q q = G.linkingMatrix from Matrix.ext hq.linkingMatrix_eq]
  · rw [hq.signature_eq, h.signature_eq]

/-- A link isotopic to a flat one is flat. -/
theorem IsFlat.of_isIsotopic (hF : F.IsFlat) (h : F.IsIsotopic F') : F'.IsFlat := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨Matrix.ext fun a b => ?_, fun C => ?_⟩
  · obtain ⟨i, rfl⟩ := π.surjective a
    obtain ⟨j, rfl⟩ := π.surjective b
    rw [hπ.linkingMatrix_eq, hF.1]
    rfl
  · simpa [Finset.map_map] using (hF.2 (C.map π.symm.toEmbedding)).of_isIsotopicVia hπ

/-- Two links on the two sides of the plane are isotopic, through the same numbering, to their
translates further away from it. -/
theorem exists_isIsotopicVia_moved (h : A.IsApart B) (hA : ∀ i t, A.curve i t 0 < 0)
    (hB : ∀ j t, 0 < B.curve j t 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ h' : (A.moved one_ne_zero (EuclideanSpace.single 0 (-a) : E3)).IsApart
        (B.moved one_ne_zero (EuclideanSpace.single 0 b : E3)),
      ((A.moved one_ne_zero (EuclideanSpace.single 0 (-a) : E3)).join
        (B.moved one_ne_zero (EuclideanSpace.single 0 b : E3)) h').IsIsotopicVia (A.join B h)
          (Equiv.refl _) := by
  set σ := Real.smoothTransition
  let ca : ℝ → E3 := fun u => EuclideanSpace.single 0 (-(σ (1 - u) * a))
  let cb : ℝ → E3 := fun u => EuclideanSpace.single 0 (σ (1 - u) * b)
  let MA : ℝ → SpatialFramedLink := fun u => A.moved one_ne_zero (ca u)
  let MB : ℝ → SpatialFramedLink := fun u => B.moved one_ne_zero (cb u)
  have hl : ∀ u i t, (MA u).curve i t 0 < 0 := fun u i t => by
    have := mul_nonneg (Real.smoothTransition.nonneg (1 - u)) ha
    simp [MA, moved, ca, σ]
    linarith [hA i t]
  have hr : ∀ u j t, 0 < (MB u).curve j t 0 := fun u j t => by
    have := mul_nonneg (Real.smoothTransition.nonneg (1 - u)) hb
    simp [MB, moved, cb, σ]
    linarith [hB j t]
  have hap : ∀ u, (MA u).IsApart (MB u) := fun u i j s t e =>
    lt_asymm (hl u i s) (e ▸ hr u j t)
  have hσ : ∀ k : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (EuclideanSpace.single (0 : Fin 3) (σ (1 - p.1) * k) : E3) := fun k => by
    rw [show (fun p : ℝ × ℝ => (EuclideanSpace.single (0 : Fin 3) (σ (1 - p.1) * k) : E3)) =
      fun p => (σ (1 - p.1) * k) • EuclideanSpace.single
        (0 : Fin 3) 1 from funext fun p => by ext i; fin_cases i <;> simp]
    exact ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
      contDiff_const).smul contDiff_const
  have h0 : ca 0 = EuclideanSpace.single 0 (-a) ∧ cb 0 = EuclideanSpace.single 0 b := by
    simp [ca, cb, σ]
  obtain ⟨ha0, hb0⟩ := h0
  rw [← ha0, ← hb0]
  refine ⟨hap 0, ?_⟩
  let M : ℝ → SpatialFramedLink := fun u => (MA u).join (MB u) (hap u)
  refine isIsotopicVia_of_family (F := M 0) (G := A.join B h) (Equiv.refl _)
    (H := fun i u => (M u).curve i) (W := fun i u => (M u).framing i)
    (fun i => ?_) (fun i => ?_) (fun i u => (M u).periodic i)
    (fun i u => (M u).deriv_ne_zero i) (fun u => (M u).eq_imp) (fun i u => (M u).isFraming i)
    (fun _ => rfl) (fun _ => rfl) (fun i => ?_) (fun i => ?_) <;>
    induction i using Fin.addCases with
    | left k => ?_
    | right k => ?_
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f))
      (funext fun u => Fin.append_left ..)).mpr ?_
    refine ContDiff.add ?_ (((A.smooth k).comp contDiff_snd).const_smul (1 : ℝ))
    simpa [ca, mul_neg] using hσ (-a)
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f))
      (funext fun u => Fin.append_right ..)).mpr ?_
    exact (hσ b).add (((B.smooth k).comp contDiff_snd).const_smul (1 : ℝ))
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f))
      (funext fun u => Fin.append_left ..)).mpr ?_
    exact (A.isFraming k).smooth.comp contDiff_snd
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f))
      (funext fun u => Fin.append_right ..)).mpr ?_
    exact (B.isFraming k).smooth.comp contDiff_snd
  · refine (Fin.append_left ..).trans (Eq.trans ?_ (Fin.append_left ..).symm)
    funext t
    simp [MA, moved, ca, σ]
  · refine (Fin.append_right ..).trans (Eq.trans ?_ (Fin.append_right ..).symm)
    funext t
    simp [MB, moved, cb, σ]
  · exact (Fin.append_left ..).trans (Fin.append_left ..).symm
  · exact (Fin.append_right ..).trans (Fin.append_right ..).symm

/-- Residues of two sublinks on the two sides of a plane add. -/
theorem HasRokhlinResidue.join {CA : Finset (Fin A.numComponents)}
    {CB : Finset (Fin B.numComponents)} {mA mB : ZMod 16} (rA : A.HasRokhlinResidue CA mA)
    (rB : B.HasRokhlinResidue CB mB) (h : A.IsApart B) (hA : ∀ i t, A.curve i t 0 < 0)
    (hB : ∀ j t, 0 < B.curve j t 0) :
    (A.join B h).HasRokhlinResidue ((CA.disjSum CB).map (joinEquiv h).toEmbedding)
      (mA + mB) := by
  obtain ⟨GA, EA, eA, heA, hCA, hdA, hEA, hKA, hmA⟩ := rA
  obtain ⟨GB, EB, eB, heB, hCB, hdB, hEB, hKB, hmB⟩ := rB
  -- the larger links on the two sides
  obtain ⟨RA, hRA⟩ := GA.exists_norm_curve_le
  obtain ⟨RB, hRB⟩ := GB.exists_norm_curve_le
  set ca : E3 := EuclideanSpace.single 0 (-(|RA| + 1))
  set cb : E3 := EuclideanSpace.single 0 (|RB| + 1)
  have hl : ∀ i t, (GA.moved one_ne_zero ca).curve i t 0 < 0 := fun i t => by
    have h₁ : |GA.curve i t 0| ≤ |RA| := le_trans
      ((PiLp.norm_apply_le (p := 2) (GA.curve i t) 0).trans (hRA i t)) (le_abs_self RA)
    simp [moved, ca]
    linarith [(abs_le.1 h₁).2]
  have hr : ∀ j t, 0 < (GB.moved one_ne_zero cb).curve j t 0 := fun j t => by
    have h₁ : |GB.curve j t 0| ≤ |RB| := le_trans
      ((PiLp.norm_apply_le (p := 2) (GB.curve j t) 0).trans (hRB j t)) (le_abs_self RB)
    simp [moved, cb]
    linarith [(abs_le.1 h₁).1]
  have hG : (GA.moved one_ne_zero ca).IsApart (GB.moved one_ne_zero cb) := fun i j s t e =>
    lt_asymm (hl i s) (e ▸ hr j t)
  set G := (GA.moved one_ne_zero ca).join (GB.moved one_ne_zero cb) hG
  obtain ⟨h', hF⟩ : ∃ h' : (A.moved one_ne_zero ca).IsApart (B.moved one_ne_zero cb),
      ((A.moved one_ne_zero ca).join (B.moved one_ne_zero cb) h').IsIsotopicVia (A.join B h)
        (Equiv.refl _) :=
    exists_isIsotopicVia_moved h hA hB (by positivity) (by positivity)
  let g := joinEquiv h'
  let e : Fin ((A.moved one_ne_zero ca).join (B.moved one_ne_zero cb) h').numComponents ↪
      Fin G.numComponents :=
    g.symm.toEmbedding.trans ((eA.sumMap eB).trans (joinEquiv hG).toEmbedding)
  have he : ∀ x, e (g x) = joinEquiv hG (Sum.map eA eB x) := fun x =>
    congrArg (fun y => joinEquiv hG (Sum.map eA eB y)) (g.symm_apply_apply x)
  have heG : ((A.moved one_ne_zero ca).join (B.moved one_ne_zero cb) h').IsExtension G e :=
    fun i => by
      obtain ⟨x, rfl⟩ := g.surjective i
      rw [he]
      rcases x with k | k
      · refine ⟨(join_curve_left hG (eA k)).trans (Eq.trans ?_ (join_curve_left h' k).symm),
          (join_framing_left hG (eA k)).trans ((heA k).2.trans (join_framing_left h' k).symm)⟩
        exact funext fun t => congrArg (fun v => ca + (1 : ℝ) • v) (congrFun (heA k).1 t)
      · refine ⟨(join_curve_right hG (eB k)).trans (Eq.trans ?_ (join_curve_right h' k).symm),
          (join_framing_right hG (eB k)).trans ((heB k).2.trans (join_framing_right h' k).symm)⟩
        exact funext fun t => congrArg (fun v => cb + (1 : ℝ) • v) (congrFun (heB k).1 t)
  have hm := @linkingMatrix_moved
  -- the even links
  obtain ⟨E, hE⟩ := exists_isSplitUnion EA EB
  obtain ⟨EA', EB', hEap, hiA, hiB, hEl, hEr, hEL⟩ := id hE
  obtain ⟨pA, hpA⟩ := id hiA
  obtain ⟨pB, hpB⟩ := id hiB
  have hK : G.IsKirbyEquivalent (EA'.join EB' hEap) :=
    IsSplitUnion.isKirbyEquivalent
      ⟨_, _, hG, GA.isIsotopic_moved ca, GB.isIsotopic_moved cb, hl, hr, isIsotopic_refl _⟩
      ⟨_, _, hEap, hiA, hiB, hEl, hEr, isIsotopic_refl _⟩ hKA hKB
  suffices r : ((A.moved one_ne_zero ca).join (B.moved one_ne_zero cb) h').HasRokhlinResidue
      ((CA.disjSum CB).map g.toEmbedding) (mA + mB) by
    have r' := r.of_isIsotopicVia hF
    convert r' using 1
    exact Finset.map_refl.symm
  have hLA : G.linkingMatrix.submatrix (joinEquiv hG) (joinEquiv hG) =
      Matrix.fromBlocks GA.linkingMatrix 0 0 GB.linkingMatrix := by
    rw [linkingMatrix_join hG hl hr, hm, hm]
    rfl
  refine ⟨G, EA'.join EB' hEap, e, heG, fun a => ?_, ?_, fun i => ?_, hK, ?_⟩
  · obtain ⟨x, rfl⟩ := (joinEquiv hG).surjective a
    have hentry : ∀ x y, G.linkingMatrix (joinEquiv hG x) (joinEquiv hG y) =
        Matrix.fromBlocks GA.linkingMatrix 0 0 GB.linkingMatrix x y := fun x y =>
      congrFun (congrFun hLA x) y
    have hsum : ∀ f : Fin G.numComponents → ZMod 2,
        ∑ j ∈ ((CA.disjSum CB).map g.toEmbedding).map e, f j =
          ∑ i ∈ CA, f (joinEquiv hG (.inl (eA i))) +
            ∑ i ∈ CB, f (joinEquiv hG (.inr (eB i))) := fun f => by
      rw [Finset.sum_map]
      refine (Finset.sum_map _ _ _).trans ?_
      exact (Finset.sum_disjSum CA CB _).trans (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => congrArg f (he (.inl i)))
        (Finset.sum_congr rfl fun i _ => congrArg f (he (.inr i))))
    refine (hsum fun j => (G.linkingMatrix (joinEquiv hG x) j : ZMod 2)).trans ?_
    simp only [hentry]
    rcases x with a | b
    · show ∑ i ∈ CA, (GA.linkingMatrix a (eA i) : ZMod 2) + ∑ _i ∈ CB, ((0 : ℤ) : ZMod 2) =
        (GA.linkingMatrix a a : ZMod 2)
      simpa using hCA a
    · show ∑ _i ∈ CA, ((0 : ℤ) : ZMod 2) + ∑ i ∈ CB, (GB.linkingMatrix b (eB i) : ZMod 2) =
        (GB.linkingMatrix b b : ZMod 2)
      simpa using hCB b
  · rw [det_linkingMatrix_join hG hl hr, hm, hm]
    exact hdA.mul hdB
  · have hev : ∀ {L L' : SpatialFramedLink} {p : Fin L.numComponents ≃ Fin L'.numComponents},
        L.IsIsotopicVia L' p → (∀ i, Even (L.framingNumber i)) →
        ∀ i, Even (L'.framingNumber i) := fun {L L' p} hp hL i => by
      obtain ⟨j, rfl⟩ := p.surjective i
      have := hp.linkingMatrix_eq j j
      simp only [linkingMatrix, dite_true] at this
      exact this ▸ hL j
    induction i using Fin.addCases with
    | left k => rw [framingNumber_join_left]; exact hev hpA hEA k
    | right k => rw [framingNumber_join_right]; exact hev hpB hEB k
  · have hA' : ∀ i t, (A.moved one_ne_zero ca).curve i t 0 < 0 := fun i t => by
      simp [moved, ca]
      linarith [hA i t, abs_nonneg RA]
    have hB' : ∀ j t, 0 < (B.moved one_ne_zero cb).curve j t 0 := fun j t => by
      simp [moved, cb]
      linarith [hB j t, abs_nonneg RB]
    have hs : ∀ (L : SpatialFramedLink) (c : E3),
        IntegralForm.signature (L.moved one_ne_zero c).linkingMatrix =
          IntegralForm.signature L.linkingMatrix := fun L c => congrArg _ (hm L c)
    have key : IntegralForm.signature (EA'.join EB' hEap).linkingMatrix -
        IntegralForm.signature G.linkingMatrix + IntegralForm.signature
          ((A.moved one_ne_zero ca).join (B.moved one_ne_zero cb) h').linkingMatrix =
        (IntegralForm.signature EA.linkingMatrix - IntegralForm.signature GA.linkingMatrix +
          IntegralForm.signature A.linkingMatrix) +
        (IntegralForm.signature EB.linkingMatrix - IntegralForm.signature GB.linkingMatrix +
          IntegralForm.signature B.linkingMatrix) := by
      linarith [signature_join hEap hEl hEr, signature_join hG hl hr, signature_join h' hA' hB',
        hpA.signature_eq, hpB.signature_eq, hs GA ca, hs GB cb, hs A ca, hs B cb]
    rw [hmA, hmB, key, ← Int.cast_add]

/-- Flat links on the two sides of a plane form a flat link. -/
theorem IsFlat.join (hFA : A.IsFlat) (hFB : B.IsFlat) (h : A.IsApart B)
    (hA : ∀ i t, A.curve i t 0 < 0) (hB : ∀ j t, 0 < B.curve j t 0) :
    (A.join B h).IsFlat := by
  refine ⟨Matrix.ext fun a b => ?_, fun C => ?_⟩
  · obtain ⟨x, rfl⟩ := (joinEquiv h).surjective a
    obtain ⟨y, rfl⟩ := (joinEquiv h).surjective b
    refine (congrFun (congrFun (linkingMatrix_join h hA hB) x) y).trans ?_
    rw [hFA.1, hFB.1]
    rcases x with x | x <;> rcases y with y | y <;> rfl
  · classical
    let T : Finset (Fin A.numComponents ⊕ Fin B.numComponents) :=
      C.map (joinEquiv h).symm.toEmbedding
    have hT : (T.toLeft.disjSum T.toRight).map (joinEquiv h).toEmbedding = C := by
      rw [Finset.toLeft_disjSum_toRight, Finset.map_map]
      simp
    rw [← hT, ← add_zero (0 : ZMod 16)]
    exact (hFA.2 _).join (hFB.2 _) h hA hB

/-- A split union of flat links is flat. -/
theorem IsFlat.of_isSplitUnion {L : SpatialFramedLink} (hFA : A.IsFlat) (hFB : B.IsFlat)
    (h : A.IsSplitUnion B L) : L.IsFlat :=
  let ⟨_, _, hap, h₁, h₂, hl, hr, hL⟩ := h
  ((hFA.of_isIsotopic h₁).join (hFB.of_isIsotopic h₂) hap hl hr).of_isIsotopic hL.symm

end Canon.SpatialFramedLink

end
