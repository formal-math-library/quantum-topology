import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.TangleComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KoszulCohomology
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# A link diagram as a marked tangle diagram

With one mark on each edge and on each free circle, the chains, the differentials of the
factorizations and the maps of the cube of the tangle diagram without boundary are those of the
cube of the link diagram.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.Marking

open MvPolynomial

variable (L : LinkDiagram) (n : ℕ)

/-- One mark on each edge and on each free circle of a link diagram. -/
abbrev ofLink : Marking (VirtualTangleDiagram.ofLinkDiagram L) :=
  ⟨fun _ => 1, fun _ => 1, fun _ _ _ _ _ => one_pos⟩

/-- The marks of a link diagram as marks of its tangle diagram. -/
def markEquiv : (ofLink L).InternalMark ≃ Mark L where
  toFun := Sum.elim
    (fun p => match p.1 with
      | ⟨.inl y, h⟩ => .inl ⟨y, h⟩
      | ⟨.inr i, _⟩ => i.elim0)
    fun q => .inr q.1
  invFun := Sum.elim (fun y => .inl ⟨⟨.inl y.1, y.2⟩, (0 : Fin 1)⟩) fun f => .inr ⟨f, (0 : Fin 1)⟩
  left_inv := by
    rintro (⟨⟨y | i, h⟩, k⟩ | ⟨f, k⟩)
    · exact congrArg (fun j => Sum.inl (Sigma.mk _ j)) (Subsingleton.elim (α := Fin 1) _ _)
    · exact i.elim0
    · exact congrArg (fun j => Sum.inr (Sigma.mk _ j)) (Subsingleton.elim (α := Fin 1) _ _)
  right_inv := by rintro (⟨y, h⟩ | f) <;> rfl

/-- The polynomials in the marks, over those in no boundary point, as the ring of marks. -/
def markRingEquiv : (ofLink L).Ring ≃+* MarkRing L :=
  (MvPolynomial.mapEquiv _ (isEmptyRingEquiv ℚ (Fin 0))).trans
    (renameEquiv ℚ (markEquiv L)).toRingEquiv

lemma markRingEquiv_X (i : (ofLink L).InternalMark) :
    markRingEquiv L (X i) = X (markEquiv L i) := by
  simp [markRingEquiv]

lemma markRingEquiv_slotVariable (y : Fin L.numCrossings × Fin 4) :
    markRingEquiv L ((ofLink L).slotVariable y) = X (markAt L y) := by
  by_cases h : L.isOutgoing y = true
  · have hs : (ofLink L).slotVariable y = X (.inl ⟨⟨.inl y, h⟩, (0 : Fin 1)⟩) := by
      exact (dif_pos (show isSource (VirtualTangleDiagram.ofLinkDiagram L) (.inl y)
          = true from h)).trans
        rfl
    rw [hs, markRingEquiv_X, markAt, dif_pos h]
    rfl
  · have h' : L.isOutgoing (L.edge y) = true := by
      have := L.edge_outgoing y
      simp only [LinkDiagram.isOutgoing] at h ⊢
      rw [this]
      simpa using h
    have hs : (ofLink L).slotVariable y = X (.inl ⟨⟨.inl (L.edge y), h'⟩, (0 : Fin 1)⟩) := by
      exact (dif_neg (show ¬ isSource (VirtualTangleDiagram.ofLinkDiagram L) (.inl y)
          = true from h)).trans
        rfl
    rw [hs, markRingEquiv_X, markAt, dif_neg h]
    rfl

lemma markRingEquiv_cornerVariable (c : Fin L.numCrossings) (k : Fin 4) :
    markRingEquiv L ((ofLink L).cornerVariable c k) =
      KhovanovRozansky.cornerVariable L c k :=
  markRingEquiv_slotVariable L _

lemma ofLink_edgeArcs (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram L)) :
    (ofLink L).edgeArcs x = [] := by
  obtain ⟨y | i, h⟩ := x
  · rfl
  · exact i.elim0

lemma ofLink_arcs :
    (ofLink L).arcs = (List.finRange L.numFreeCircles).map
      fun f => (X (.inr ⟨f, (0 : Fin 1)⟩), X (.inr ⟨f, (0 : Fin 1)⟩)) := by
  rw [arcs, List.flatMap_eq_nil_iff.2 fun x _ => ofLink_edgeArcs L x, List.nil_append,
    List.map_eq_flatMap]
  exact congrArg (fun g => List.flatMap g (List.finRange L.numFreeCircles))
    (funext fun f => by simp [circleArcs, circlePoints])

lemma ofLink_numRows : (ofLink L).numRows = KhovanovRozansky.numRows L := by
  simp only [numRows, ofLink_arcs, List.length_map, List.length_finRange]
  rfl

/-- A row of the link diagram as a row of its tangle diagram. -/
def linkRow : Fin (KhovanovRozansky.numRows L) ↪ Fin (ofLink L).numRows :=
  (finCongr (ofLink_numRows L).symm).toEmbedding

lemma linkRow_castAdd (r : Fin (L.numCrossings * 2)) :
    linkRow L (Fin.castAdd _ r) = Fin.castAdd _ r :=
  Fin.ext rfl

lemma markRingEquiv_arc (f : Fin L.numFreeCircles) :
    ∃ j : Fin (ofLink L).arcs.length, linkRow L (Fin.natAdd _ f) = Fin.natAdd _ j ∧
      (ofLink L).arcs.get j = (X (.inr ⟨f, (0 : Fin 1)⟩), X (.inr ⟨f, (0 : Fin 1)⟩)) := by
  refine ⟨⟨f, by rw [ofLink_arcs]; simp⟩, Fin.ext rfl, ?_⟩
  simp [ofLink_arcs]

lemma map_crossingFirst {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) {P : Prop}
    {_ : Decidable P} {x : Fin 4 → R} {x' : Fin 4 → S} (hx : ∀ k, φ (x k) = x' k) (t : Fin 2) :
    φ ((if P then ![wideEdgeFirst n (x 0) (x 1) (x 2) (x 3),
        wideEdgeSecond n (x 0) (x 1) (x 2) (x 3)]
      else ![arcPolynomial n (x 0) (x 3), arcPolynomial n (x 1) (x 2)]) t) =
      (if P then ![wideEdgeFirst n (x' 0) (x' 1) (x' 2) (x' 3),
        wideEdgeSecond n (x' 0) (x' 1) (x' 2) (x' 3)]
      else ![arcPolynomial n (x' 0) (x' 3), arcPolynomial n (x' 1) (x' 2)]) t := by
  split <;> fin_cases t <;>
    simp [wideEdgeFirst, wideEdgeSecond, map_powerSumDiffSum, map_powerSumDiffProd,
      map_arcPolynomial, hx]

lemma map_crossingSecond {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {P : Prop}
    {_ : Decidable P} {x : Fin 4 → R} {x' : Fin 4 → S} (hx : ∀ k, φ (x k) = x' k) (t : Fin 2) :
    φ ((if P then ![x 0 + x 1 - x 2 - x 3, x 0 * x 1 - x 2 * x 3]
      else ![x 0 - x 3, x 1 - x 2]) t) =
      (if P then ![x' 0 + x' 1 - x' 2 - x' 3, x' 0 * x' 1 - x' 2 * x' 3]
      else ![x' 0 - x' 3, x' 1 - x' 2]) t := by
  split <;> fin_cases t <;> simp [hx]

lemma map_chi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) {P : Prop}
    {_ : Decidable P} {q : Bool} (h : P ↔ q = false) {x : Fin 4 → R} {x' : Fin 4 → S}
    (hx : ∀ k, φ (x k) = x' k) (p : Fin 2) :
    ((if P then chiZero n (x 0) (x 1) (x 2) (x 3) else chiOne n (x 0) (x 1) (x 2) (x 3)) p).map φ =
      (if q then chiOne n (x' 0) (x' 1) (x' 2) (x' 3)
        else chiZero n (x' 0) (x' 1) (x' 2) (x' 3)) p := by
  ext i j
  cases q
  · rw [if_pos (h.2 rfl)]
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [chiZero, map_crossCoeff, hx]
  · rw [if_neg fun hP => Bool.noConfusion (h.1 hP)]
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [chiOne, map_crossCoeff, hx]

variable (s : Finset (Fin L.numCrossings))

lemma markRingEquiv_first (r : Fin (KhovanovRozansky.numRows L)) :
    markRingEquiv L ((ofLink L).first n s (linkRow L r)) = resolutionFirst L n s r := by
  induction r using Fin.addCases with
  | left r =>
    refine (congrArg (fun r => markRingEquiv L ((ofLink L).first n s r))
      (linkRow_castAdd L r)).trans ?_
    refine (congrArg (markRingEquiv L) (Fin.append_left _ _ r)).trans
      (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    exact map_crossingFirst (markRingEquiv L).toRingHom n
      (markRingEquiv_cornerVariable L (finProdFinEquiv.symm r).1) _
  | right f =>
    obtain ⟨j, hj, harc⟩ := markRingEquiv_arc L f
    refine (congrArg (fun r => markRingEquiv L ((ofLink L).first n s r)) hj).trans ?_
    refine (congrArg (markRingEquiv L) (Fin.append_right _ _ j)).trans
      (Eq.trans ?_ (Fin.append_right _ _ f).symm)
    rw [harc, map_arcPolynomial, markRingEquiv_X]
    rfl

lemma markRingEquiv_second (r : Fin (KhovanovRozansky.numRows L)) :
    markRingEquiv L ((ofLink L).second s (linkRow L r)) = resolutionSecond L s r := by
  induction r using Fin.addCases with
  | left r =>
    refine (congrArg (fun r => markRingEquiv L ((ofLink L).second s r))
      (linkRow_castAdd L r)).trans ?_
    refine (congrArg (markRingEquiv L) (Fin.append_left _ _ r)).trans
      (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    exact map_crossingSecond (markRingEquiv L).toRingHom
      (markRingEquiv_cornerVariable L (finProdFinEquiv.symm r).1) _
  | right f =>
    obtain ⟨j, hj, harc⟩ := markRingEquiv_arc L f
    refine (congrArg (fun r => markRingEquiv L ((ofLink L).second s r)) hj).trans ?_
    refine (congrArg (markRingEquiv L) (Fin.append_right _ _ j)).trans
      (Eq.trans ?_ (Fin.append_right _ _ f).symm)
    rw [harc, sub_self, map_zero]

lemma ofLink_rowDegree (r : Fin (KhovanovRozansky.numRows L)) :
    (ofLink L).rowDegree n s (linkRow L r) = KhovanovRozansky.rowDegree L n s r := by
  induction r using Fin.addCases with
  | left r =>
    refine (congrArg ((ofLink L).rowDegree n s) (linkRow_castAdd L r)).trans ?_
    refine (Fin.append_left _ _ r).trans ?_
    unfold KhovanovRozansky.rowDegree
    rw [Fin.append_left]
    rfl
  | right f =>
    obtain ⟨j, hj, -⟩ := markRingEquiv_arc L f
    refine (congrArg ((ofLink L).rowDegree n s) hj).trans ?_
    refine (Fin.append_right _ _ j).trans ?_
    unfold KhovanovRozansky.rowDegree
    rw [Fin.append_right]

/-- A chain on the rows of the tangle diagram as a chain of the resolution. -/
def linkChain (v : Finset (Fin (ofLink L).numRows) → (ofLink L).Ring) : ResolutionChain L :=
  fun S => markRingEquiv L (v (S.map (linkRow L)))

lemma map_koszulDifferential_cast {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m m' : ℕ} (h : m' = m) (a b : Fin m → R) (f : Finset (Fin m) → R) (T : Finset (Fin m')) :
    φ (koszulDifferential a b f (T.map (finCongr h).toEmbedding)) =
      koszulDifferential (fun r => φ (a (finCongr h r))) (fun r => φ (b (finCongr h r)))
        (fun U => φ (f (U.map (finCongr h).toEmbedding))) T := by
  subst h
  simp only [finCongr_refl, Equiv.refl_toEmbedding, Finset.map_refl, Equiv.refl_apply]
  exact map_koszulDifferential φ a b f T

lemma map_pairMap_cast {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N K K' : ℕ}
    (h : N * 2 + K' = N * 2 + K) (c : Fin N) (U : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (f : Finset (Fin (N * 2 + K)) → R) (T : Finset (Fin (N * 2 + K'))) :
    φ (PairMap.map c U f (T.map (finCongr h).toEmbedding)) =
      PairMap.map c (fun p => (U p).map φ) (fun V => φ (f (V.map (finCongr h).toEmbedding))) T := by
  obtain rfl : K' = K := by omega
  simp only [finCongr_refl, Equiv.refl_toEmbedding, Finset.map_refl, PairMap.map_apply, map_sum,
    map_mul]
  refine Finset.sum_congr rfl fun V _ => congrArg (· * _) ?_
  unfold localEntry
  split
  · rfl
  · exact map_zero φ

lemma linkChain_koszulDifferential (v : Finset (Fin (ofLink L).numRows) → (ofLink L).Ring) :
    linkChain L (koszulDifferential ((ofLink L).first n s) ((ofLink L).second s) v) =
      resolutionDifferential L n s (linkChain L v) := by
  funext S
  refine (map_koszulDifferential_cast (markRingEquiv L).toRingHom (ofLink_numRows L).symm _ _ v
    S).trans ?_
  show _ = koszulDifferential (resolutionFirst L n s) (resolutionSecond L s) (linkChain L v) S
  rw [show resolutionFirst L n s = fun r => markRingEquiv L ((ofLink L).first n s (linkRow L r))
      from funext fun r => (markRingEquiv_first L n s r).symm,
    show resolutionSecond L s = fun r => markRingEquiv L ((ofLink L).second s (linkRow L r))
      from funext fun r => (markRingEquiv_second L s r).symm]
  rfl

lemma linkChain_neighbourMap {c : Fin L.numCrossings}
    (hc : EndsAt (VirtualTangleDiagram.ofLinkDiagram L) s c)
    (v : Finset (Fin (ofLink L).numRows) → (ofLink L).Ring) :
    linkChain L ((ofLink L).neighbourMap n s c v) = edgeMap n L c (linkChain L v) := by
  funext S
  refine (map_pairMap_cast (markRingEquiv L).toRingHom (ofLink_numRows L).symm c _ v S).trans ?_
  have hφ := markRingEquiv_cornerVariable L c
  show _ = PairMap.map c (if L.isPositive c then _ else _) (linkChain L v) S
  refine congrArg (fun U => PairMap.map c U (linkChain L v) S) (funext fun p => ?_)
  exact map_chi (markRingEquiv L).toRingHom n hc hφ p

/-- The one basis vector of the markless circles, of which there are none. -/
def noCircle : (ofLink L).CircleBasis n := fun f => absurd f.2 one_ne_zero

lemma eq_noCircle (e : (ofLink L).CircleBasis n) : e = noCircle L n :=
  funext fun f => absurd f.2 one_ne_zero

/-- A chain of the tangle diagram in degree `i` as a chain of the cube of the link diagram. -/
def linkCube (i : ℤ) (v : ((ofLink L).chains n rfl i).Carrier) : CubeChain L := fun t =>
  if h : height (VirtualTangleDiagram.ofLinkDiagram L) t = i then
    linkChain L (v (⟨t, h⟩, noCircle L n))
  else 0

lemma linkCube_apply (i : ℤ) (v : ((ofLink L).chains n rfl i).Carrier)
    (y : (ofLink L).Summand n i) : linkCube L n i v y.1.1 = linkChain L (v y) := by
  obtain ⟨⟨t, h⟩, e⟩ := y
  exact (dif_pos h).trans (by rw [eq_noCircle L n e])

lemma linkCube_bijOn (i : ℤ) :
    Set.BijOn (linkCube L n i) Set.univ {f | ∀ t, resolutionHeight L t ≠ i → f t = 0} := by
  refine ⟨fun v _ t ht => dif_neg ht, fun v _ w _ h => funext fun y => funext fun S => ?_,
    fun f hf => ?_⟩
  · have h' := congrFun (congrFun h y.1.1)
      (S.map (finCongr (ofLink_numRows L)).toEmbedding)
    rw [linkCube_apply, linkCube_apply] at h'
    have hS : (S.map (finCongr (ofLink_numRows L)).toEmbedding).map (linkRow L) = S := by
      rw [Finset.map_map]
      convert S.map_refl
      exact Function.Embedding.ext fun r => Fin.ext rfl
    have h'' := (markRingEquiv L).injective h'
    rwa [hS] at h''
  · refine ⟨fun y S => (markRingEquiv L).symm
      (f y.1.1 (S.map (finCongr (ofLink_numRows L)).toEmbedding)), Set.mem_univ _,
      funext fun t => ?_⟩
    by_cases ht : height (VirtualTangleDiagram.ofLinkDiagram L) t = i
    · refine (dif_pos ht).trans (funext fun S => ?_)
      refine (RingEquiv.apply_symm_apply _ _).trans (congrArg (f t) ?_)
      rw [Finset.map_map]
      convert S.map_refl
      exact Function.Embedding.ext fun r => Fin.ext rfl
    · exact (dif_neg ht).trans (hf t ht).symm

lemma linkCube_of_height (i : ℤ) (v : ((ofLink L).chains n rfl i).Carrier)
    (t : Finset (Fin L.numCrossings)) (h : height (VirtualTangleDiagram.ofLinkDiagram L) t = i) :
    linkCube L n i v t = linkChain L (v (⟨t, h⟩, noCircle L n)) :=
  dif_pos h

lemma linkCube_of_ne (i : ℤ) (v : ((ofLink L).chains n rfl i).Carrier)
    (t : Finset (Fin L.numCrossings)) (h : height (VirtualTangleDiagram.ofLinkDiagram L) t ≠ i) :
    linkCube L n i v t = 0 :=
  dif_neg h

lemma linkCube_differential (i : ℤ) (v : ((ofLink L).chains n rfl i).Carrier) :
    linkCube L n i (((ofLink L).chains n rfl i).differential v) =
      factorizationDifferential n L (linkCube L n i v) := by
  funext t
  show linkCube L n i _ t = resolutionDifferential L n t (linkCube L n i v t)
  by_cases ht : height (VirtualTangleDiagram.ofLinkDiagram L) t = i
  · rw [linkCube_of_height L n i _ t ht, linkCube_of_height L n i v t ht]
    have he : (Fintype.card (ofLink L).MarklessCircle : ZMod 2) = 0 := by
      rw [Fintype.card_eq_zero_iff.2 ⟨fun f => absurd f.2 one_ne_zero⟩, Nat.cast_zero]
    let w := v (⟨t, ht⟩, noCircle L n)
    refine (congrArg (linkChain L) ?_).trans (linkChain_koszulDifferential L n t w)
    exact LinearMap.congr_fun ((MatrixFactorization.shift_differential
      ((ofLink L).koszulPart n rfl t) _ _).trans (if_pos he)) _
  · rw [linkCube_of_ne L n i _ t ht, linkCube_of_ne L n i v t ht, map_zero]

lemma linkCube_cubeMap (i : ℤ) (v : ((ofLink L).chains n rfl i).Carrier) :
    linkCube L n (i + 1) ((ofLink L).cubeMap n rfl i v) =
      KhovanovRozansky.linkCubeDifferential n L (linkCube L n i v) := by
  classical
  funext t
  show _ = (∑ c, if (c ∈ t ↔ L.isPositive c = false) then
      ((-1 : ℚ) ^ (t.filter fun b => c < b).card) •
        (edgeMap n L c).comp (LinearMap.proj (R := ℚ) (φ := fun _ => ResolutionChain L)
          (symmDiff t {c}))
    else 0) (linkCube L n i v)
  rw [LinearMap.sum_apply]
  by_cases ht : height (VirtualTangleDiagram.ofLinkDiagram L) t = i + 1
  · refine (dif_pos ht).trans (funext fun S => ?_)
    rw [Finset.sum_apply]
    show markRingEquiv L
      (((ofLink L).cubeMap n rfl i v (⟨t, ht⟩, noCircle L n)) (S.map (linkRow L))) = _
    rw [cubeMap_apply]
    show markRingEquiv L ((Finset.univ.sum _ : Finset (Fin (ofLink L).numRows) → (ofLink L).Ring)
      (S.map (linkRow L))) = _
    rw [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : EndsAt (VirtualTangleDiagram.ofLinkDiagram L) t c
    · refine (congrArg (fun g : Finset (Fin (ofLink L).numRows) → (ofLink L).Ring =>
        markRingEquiv L (g (S.map (linkRow L)))) (dif_pos hc)).trans ?_
      refine Eq.trans ?_ (congrArg
        (fun g : CubeChain L →ₗ[ℚ] ResolutionChain L => g (linkCube L n i v) S)
        (if_pos (show c ∈ t ↔ L.isPositive c = false from hc))).symm
      show markRingEquiv L (edgeSign (VirtualTangleDiagram.ofLinkDiagram L) t c •
        (ofLink L).neighbourMap n t c _ (S.map (linkRow L))) =
        ((-1 : ℚ) ^ (t.filter fun b => c < b).card) •
          edgeMap n L c (linkCube L n i v (symmDiff t {c})) S
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      refine congrArg₂ (· • ·) (by simp [edgeSign]) ?_
      refine (congrFun (linkChain_neighbourMap L n t hc _) S).trans
        (congrArg (fun g => edgeMap n L c g S) ?_)
      exact (linkCube_of_height L n i v (symmDiff t {c})
        (add_right_cancel ((height_symmDiff (D := VirtualTangleDiagram.ofLinkDiagram L)
            hc).symm.trans
          ht))).symm
    · refine (congrArg (fun g : Finset (Fin (ofLink L).numRows) → (ofLink L).Ring =>
        markRingEquiv L (g (S.map (linkRow L)))) (dif_neg hc)).trans ?_
      refine Eq.trans ?_ (congrArg
        (fun g : CubeChain L →ₗ[ℚ] ResolutionChain L => g (linkCube L n i v) S)
        (if_neg (show ¬ (c ∈ t ↔ L.isPositive c = false) from hc))).symm
      exact map_zero _
  · refine (linkCube_of_ne L n (i + 1) _ t ht).trans (Finset.sum_eq_zero fun c _ => ?_).symm
    by_cases hc : c ∈ t ↔ L.isPositive c = false
    · rw [if_pos hc]
      show ((-1 : ℚ) ^ (t.filter fun b => c < b).card) •
        edgeMap n L c (linkCube L n i v (symmDiff t {c})) = 0
      rw [linkCube_of_ne L n i v (symmDiff t {c}) fun h => ht
        ((height_symmDiff (D := VirtualTangleDiagram.ofLinkDiagram L) hc).trans (congrArg (· + 1)
            h)),
        map_zero, smul_zero]
    · rw [if_neg hc, LinearMap.zero_apply]

lemma chains_grading (i : ℤ) (y : (ofLink L).Summand n i)
    (S : Finset (Fin (KhovanovRozansky.numRows L))) (a : (ofLink L).InternalMark →₀ ℕ) :
    ((ofLink L).chains n rfl i).parity ⟨y, S.map (linkRow L), a⟩ =
        (S.card : ZMod 2) ∧
      ((ofLink L).chains n rfl i).degree ⟨y, S.map (linkRow L), a⟩ =
        2 * (a.degree : ℤ) + basisDegree L n y.1.1 S + resolutionShift n L y.1.1 := by
  have he : Fintype.card (ofLink L).MarklessCircle = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun f => one_ne_zero f.2⟩
  have hz : (ofLink L).circleDegree n y.2 = 0 :=
    Finset.sum_eq_zero fun f _ => absurd f.2 one_ne_zero
  constructor
  · show ((S.map (linkRow L)).card : ZMod 2) + (Fintype.card (ofLink L).MarklessCircle : ZMod 2) = _
    rw [he, Finset.card_map, Nat.cast_zero, add_zero]
  · show -(y.1.1.card : ℤ) + ∑ r ∈ S.map (linkRow L), (ofLink L).rowDegree n y.1.1 r +
      2 * (a.degree : ℤ) + (quantumShift (VirtualTangleDiagram.ofLinkDiagram L) n y.1.1 +
        (ofLink L).circleDegree n y.2) = _
    rw [Finset.sum_map, Finset.sum_congr rfl fun r _ => ofLink_rowDegree L n y.1.1 r, hz]
    simp only [basisDegree]
    change _ + (resolutionShift n L y.1.1 + 0) = _
    exact (by intros; omega : ∀ A B C D : ℤ, -A + B + 2 * C + (D + 0) = 2 * C + (B - A) + D) _ _ _ _

lemma markRingEquiv_monomial (a : (ofLink L).InternalMark →₀ ℕ) :
    markRingEquiv L (monomial a 1) = monomial (a.mapDomain (markEquiv L)) 1 := by
  simp [markRingEquiv, rename_monomial]

lemma linkCube_basis_mem (i : ℤ) (x : ((ofLink L).chains n rfl i).Index) :
    linkCube L n i (((ofLink L).chains n rfl i).basis x) ∈
      cubePart n L (((ofLink L).chains n rfl i).parity x) i
        (((ofLink L).chains n rfl i).degree x) := by
  classical
  obtain ⟨y, S', a⟩ := x
  intro t
  refine ⟨fun ht => linkCube_of_ne L n i _ t ht, fun S m hm => ?_⟩
  by_cases ht : height (VirtualTangleDiagram.ofLinkDiagram L) t = i
  · rw [linkCube_of_height L n i _ t ht] at hm
    change (markRingEquiv L ((Pi.basis fun z => ((ofLink L).summand n rfl i z).basis)
      ⟨y, S', a⟩ (⟨t, ht⟩, noCircle L n) (S.map (linkRow L)))).coeff m ≠ 0 at hm
    rw [Pi.basis_apply] at hm
    by_cases hy : (⟨t, ht⟩, noCircle L n) = y
    · subst hy
      rw [Pi.single_eq_same] at hm
      change (markRingEquiv L ((Pi.basis fun _ => basisMonomials (ofLink L).InternalMark
        (MvPolynomial (Fin 0) ℚ)) ⟨S', a⟩ (S.map (linkRow L)))).coeff m ≠ 0 at hm
      rw [Pi.basis_apply, coe_basisMonomials] at hm
      by_cases hS : S.map (linkRow L) = S'
      · subst hS
        rw [Pi.single_eq_same, markRingEquiv_monomial, coeff_monomial] at hm
        obtain rfl : a.mapDomain (markEquiv L) = m := by simpa using hm
        obtain ⟨hp, hd⟩ := chains_grading L n i (⟨t, ht⟩, noCircle L n) S a
        refine ⟨hp.symm, ?_⟩
        have hdeg : (a.mapDomain (markEquiv L)).degree = a.degree := Finsupp.degree_mapDomain _ _
        refine (Eq.trans ?_ (congrArg (· - resolutionShift n L t) hd.symm))
        rw [hdeg]
        exact (by intros; omega : ∀ A B C : ℤ, A + B = A + B + C - C) _ _ _
      · rw [Pi.single_eq_of_ne hS, map_zero, coeff_zero] at hm
        exact absurd rfl hm
    · rw [Pi.single_eq_of_ne hy] at hm
      exact absurd ((congrArg (coeff m) (map_zero (markRingEquiv L))).trans (coeff_zero m)) hm
  · rw [linkCube_of_ne L n i _ t ht] at hm
    exact absurd (coeff_zero m) hm

end Canon.LinkHomology.KhovanovRozansky.Marking

end
