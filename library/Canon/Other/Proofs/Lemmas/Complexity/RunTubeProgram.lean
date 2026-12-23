import Canon.Other.Proofs.Lemmas.Complexity.ClassCount
import Canon.Other.Proofs.Lemmas.Complexity.Program.Binary
import Canon.Other.Proofs.Lemmas.Complexity.Program.IndexOf
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.FaceList

/-!
# The faces of the exterior of a tube of runs, by programs

From a list of runs, and a bound on their coordinates in unary, the faces of the triangulation of
the exterior of their tube are listed in polynomial time.

## Main results

* `Canon.Complexity.IsPolyTimeFun.runTubeFaceList`: the program of `RunTube.faceList`.
-/

-- the instances on nested products of integers need a longer search
set_option synthInstance.maxSize 500

namespace Canon.Complexity.IsPolyTimeFun

open RunTube

variable {W : Type} [BitCoded W]

/-- The order of two integers. -/
theorem intLE {f g : W → ℤ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun w => decide (f w ≤ g w) :=
  (hg.intLT hf).not.congr fun w => by simp [← decide_not]

/-- The smaller of two integers. -/
theorem intMin {f g : W → ℤ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun w => min (f w) (g w) :=
  ((hf.intLE hg).bite hf hg).congr fun w => by
    rcases le_or_gt (f w) (g w) with h | h
    · simp [h]
    · simp [h.not_ge, h.le]

/-- The larger of two integers. -/
theorem intMax {f g : W → ℤ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun w => max (f w) (g w) :=
  ((hf.intLE hg).bite hg hf).congr fun w => by
    rcases le_or_gt (f w) (g w) with h | h
    · simp [h]
    · simp [h.not_ge, h.le]

/-- All sublists of the first `k` entries of a list, for a fixed `k`. -/
theorem sublistsTake {f : W → List ℕ} (hf : IsPolyTimeFun f) (k : ℕ) :
    IsPolyTimeFun fun w => ((f w).take k).sublists := by
  induction k generalizing f with
  | zero => exact (const [[]]).congr fun w => by simp
  | succ k ih =>
    refine ((hf.head?).isSome.bite ((ih hf.tail).flatMap
      (g := fun w (x : List ℕ) => [x, (f w).head?.getD 0 :: x])
      (id.snd.cons (((hf.head?.getD (const 0)).comp id.fst |>.cons id.snd).cons (const []))))
      (const [[]])).congr fun w => ?_
    rcases f w with _ | ⟨a, l⟩
    · simp
    · simp [List.sublists_cons]

variable {R : W → List Run} {M : W → ℕ}

/-- The largest absolute value of a coordinate, searched below a unary bound. -/
theorem runTubeCoordBound (hR : IsPolyTimeFun R) (hM : IsPolyTimeFun M)
    (hb : ∀ w, coordBound (R w) ≤ M w) : IsPolyTimeFun fun w => coordBound (R w) := by
  let big : ℕ → Run → Bool := fun m r =>
    decide ((m : ℤ) < |r.1.1|) || decide ((m : ℤ) < |r.1.2.1|) || decide ((m : ℤ) < |r.1.2.2|) ||
      decide ((m : ℤ) < |r.2.1|) || decide ((m : ℤ) < |r.2.2.1|) || decide ((m : ℤ) < |r.2.2.2|)
  have hbig : ∀ (S : List Run) (m : ℕ), S.any (big m) = decide (m < coordBound S) := by
    intro S m
    induction S with
    | nil => simp [coordBound]
    | cons r S ih =>
      have hc : coordBound (r :: S) = max (coordBound S) (max (max r.1.1.natAbs r.1.2.1.natAbs)
          (max (max r.1.2.2.natAbs r.2.1.natAbs) (max r.2.2.1.natAbs r.2.2.2.natAbs))) := rfl
      rw [List.any_cons, ih, hc, Bool.eq_iff_iff]
      simp only [big, Bool.or_eq_true, decide_eq_true_eq, lt_max_iff, Int.abs_eq_natAbs,
        Nat.cast_lt]
      tauto
  refine ((hM.listRange.filter (p := fun w m => (R w).any (big m))
    ((hR.comp id.fst).any (p := fun (q : W × ℕ) r => big q.2 r) ?_)).listLength).congr fun w => ?_
  · have hm : IsPolyTimeFun fun q : (W × ℕ) × Run => (q.1.2 : ℤ) := id.fst.snd.intCast
    exact (((((hm.intLT id.snd.fst.fst.intAbs).or (hm.intLT id.snd.fst.snd.fst.intAbs)).or
      (hm.intLT id.snd.fst.snd.snd.intAbs)).or (hm.intLT id.snd.snd.fst.intAbs)).or
        (hm.intLT id.snd.snd.snd.fst.intAbs)).or (hm.intLT id.snd.snd.snd.snd.intAbs)
  · simp only [hbig]
    induction M w, hb w using Nat.le_induction with
    | base => rw [List.filter_eq_self.2 fun m hm => by simpa using hm, List.length_range]
    | succ n hn ih => simp [List.range_succ, List.filter_append, ih, hn.not_gt]

variable (hR : IsPolyTimeFun R) (hN : IsPolyTimeFun fun w => boxRadius (R w))

include hN in
theorem runTubePlanes : IsPolyTimeFun fun w => planes (R w) :=
  map (g := fun w (m : ℕ) => (m : ℤ) - boxRadius (R w)) (((const 2).mul hN).add (const 1)).listRange
    (id.snd.intCast.intSub (hN.comp id.fst).intCast)

include hN in
theorem runTubeLevels : IsPolyTimeFun fun w => levels (R w) :=
  hN.intCast.intNeg.cons ((const (-2 : ℤ)).cons ((const (-1 : ℤ)).cons ((const (0 : ℤ)).cons
    ((const (1 : ℤ)).cons ((const (2 : ℤ)).cons ((const (3 : ℤ)).cons
      (hN.intCast.cons (const []))))))))

theorem runTubeCoversPlane {a b i : W → ℤ} (ha : IsPolyTimeFun a) (hb : IsPolyTimeFun b)
    (hi : IsPolyTimeFun i) : IsPolyTimeFun fun w => coversPlane (a w) (b w) (i w) :=
  (((const (2 : ℤ)).intMul (ha.intMin hb)).intLE hi).and
    (hi.intLE ((const (2 : ℤ)).intMul (ha.intMax hb)))

include hR in
theorem runTubeCellInTube {i j k : W → ℤ} (hi : IsPolyTimeFun i) (hj : IsPolyTimeFun j)
    (hk : IsPolyTimeFun k) : IsPolyTimeFun fun w => cellInTube (R w) (i w) (j w) (k w) := by
  have hw : IsPolyTimeFun fun q : W × Run => q.1 := id.fst
  have hs : IsPolyTimeFun fun q : W × Run => q.2.1 := id.snd.fst
  have he : IsPolyTimeFun fun q : W × Run => q.2.2 := id.snd.snd
  have hx : IsPolyTimeFun fun q : W × Run => coversPlane q.2.1.1 q.2.2.1 (i q.1) :=
    runTubeCoversPlane hs.fst he.fst (hi.comp hw)
  have hy : IsPolyTimeFun fun q : W × Run => coversPlane q.2.1.2.1 q.2.2.2.1 (j q.1) :=
    runTubeCoversPlane hs.snd.fst he.snd.fst (hj.comp hw)
  have hz : IsPolyTimeFun fun q : W × Run => coversPlane q.2.1.2.2 q.2.2.2.2 (k q.1) :=
    runTubeCoversPlane hs.snd.snd he.snd.snd (hk.comp hw)
  have h := hR.any (p := fun w (r : Run) => coversPlane r.1.1 r.2.1 (i w) &&
      coversPlane r.1.2.1 r.2.2.1 (j w) && coversPlane r.1.2.2 r.2.2.2 (k w)) ((hx.and hy).and hz)
  exact h.congr fun w => by rw [cellInTube]

include hR hN in
theorem runTubeCellProfile {i j : W → ℤ} (hi : IsPolyTimeFun i) (hj : IsPolyTimeFun j) :
    IsPolyTimeFun fun w => cellProfile (R w) (i w) (j w) := by
  have hI : IsPolyTimeFun fun w => (boxRadius (R w) : ℤ) := hN.intCast
  have hin := (((hI.intNeg.intLE hi).and (hi.intLT hI)).and (hI.intNeg.intLE hj)).and (hj.intLT hI)
  refine (hin.bite (map (g := fun w (k : ℕ) => cellInTube (R w) (i w) (j w)
      ((levels (R w)).getD k 0)) (const (List.range 7)) ?_) (const [])).congr fun w => ?_
  · refine runTubeCellInTube (hR.comp id.fst) (hi.comp id.fst) (hj.comp id.fst) ?_
    exact (((runTubeLevels hN).comp id.fst).getElem? id.snd |>.getD (const 0)).congr fun q =>
      (List.getD_eq_getElem?_getD).symm
  · unfold cellProfile
    split_ifs with h
    · simp [h]
    · simp only [not_and_or] at h
      rcases h with h | h | h | h <;> simp [h]

include hR hN in
theorem runTubeIsSpan {a b y : W → ℤ} {p : W → List Bool} (ha : IsPolyTimeFun a)
    (hb : IsPolyTimeFun b) (hy : IsPolyTimeFun y) (hp : IsPolyTimeFun p) :
    IsPolyTimeFun fun w => isSpan (R w) (a w) (b w) (y w) (p w) := by
  refine (((all (p := fun w (x : ℤ) => !(decide (a w ≤ x) && decide (x < b w)) ||
        decide (cellProfile (R w) x (y w) = p w)) (runTubePlanes hN)
      ((((ha.comp id.fst).intLE id.snd).and (id.snd.intLT (hb.comp id.fst))).not.or
        ((runTubeCellProfile (hR.comp id.fst) (hN.comp id.fst) id.snd (hy.comp id.fst)).beq
          (hp.comp id.fst)))).and
      ((runTubeCellProfile hR hN (ha.intSub (const 1)) hy).beq hp).not).and
      ((runTubeCellProfile hR hN hb hy).beq hp).not).congr fun w => ?_
  simp [isSpan, beq_eq_decide]

include hR hN in
theorem runTubeIsBlock {a b c d : W → ℤ} (ha : IsPolyTimeFun a) (hb : IsPolyTimeFun b)
    (hc : IsPolyTimeFun c) (hd : IsPolyTimeFun d) :
    IsPolyTimeFun fun w => isBlock (R w) (a w) (b w) (c w) (d w) :=
  have hp := runTubeCellProfile hR hN ha hc
  ((((ha.intLT hb).and (hc.intLT hd)).and
    (all (p := fun w (y : ℤ) => !(decide (c w ≤ y) && decide (y < d w)) ||
        isSpan (R w) (a w) (b w) y (cellProfile (R w) (a w) (c w))) (runTubePlanes hN)
      ((((hc.comp id.fst).intLE id.snd).and (id.snd.intLT (hd.comp id.fst))).not.or
        (runTubeIsSpan (hR.comp id.fst) (hN.comp id.fst) (ha.comp id.fst) (hb.comp id.fst) id.snd
          (hp.comp id.fst))))).and
    (runTubeIsSpan hR hN ha hb (hc.intSub (const 1)) hp).not).and
      (runTubeIsSpan hR hN ha hb hd hp).not

include hR hN in
theorem runTubeBlocks : IsPolyTimeFun fun w => blocks (R w) := by
  have hP := runTubePlanes hN
  refine flatMap (g := fun w a => (planes (R w)).flatMap fun b => (planes (R w)).flatMap fun c =>
    ((planes (R w)).filter (isBlock (R w) a b c)).map fun d => (a, b, c, d)) hP ?_
  refine flatMap (g := fun (p : W × ℤ) b => (planes (R p.1)).flatMap fun c =>
    ((planes (R p.1)).filter (isBlock (R p.1) p.2 b c)).map fun d => (p.2, b, c, d))
    (hP.comp id.fst) ?_
  refine flatMap (g := fun (p : (W × ℤ) × ℤ) c =>
    ((planes (R p.1.1)).filter (isBlock (R p.1.1) p.1.2 p.2 c)).map fun d => (p.1.2, p.2, c, d))
    (hP.comp id.fst.fst) ?_
  refine map (g := fun (p : ((W × ℤ) × ℤ) × ℤ) d => (p.1.1.2, p.1.2, p.2, d))
    ((hP.comp id.fst.fst.fst).filter
      (p := fun (p : ((W × ℤ) × ℤ) × ℤ) d => isBlock (R p.1.1.1) p.1.1.2 p.1.2 p.2 d) ?_) ?_
  · exact runTubeIsBlock (hR.comp id.fst.fst.fst.fst) (hN.comp id.fst.fst.fst.fst)
        id.fst.fst.fst.snd
      id.fst.fst.snd id.fst.snd id.snd
  · exact id.fst.fst.fst.snd.pair (id.fst.fst.snd.pair (id.fst.snd.pair id.snd))

include hR hN in
theorem runTubeCorners : IsPolyTimeFun fun w => corners (R w) := by
  have hP := runTubePlanes hN
  refine flatMap (g := fun w x => ((planes (R w)).filter (isCorner (R w) x)).map fun y => (x, y))
    hP ?_
  refine map (g := fun (p : W × ℤ) y => (p.2, y))
    ((hP.comp id.fst).filter (p := fun (p : W × ℤ) y => isCorner (R p.1) p.2 y) ?_)
    (id.fst.snd.pair id.snd)
  refine (any (p := fun (q : (W × ℤ) × ℤ) (B : Block) =>
      (decide (q.1.2 = B.1) || decide (q.1.2 = B.2.1)) &&
        (decide (q.2 = B.2.2.1) || decide (q.2 = B.2.2.2)))
    ((runTubeBlocks hR hN).comp id.fst.fst) ?_).congr fun q => by simp [isCorner, beq_eq_decide]
  exact ((id.fst.fst.snd.beq id.snd.fst).or (id.fst.fst.snd.beq id.snd.snd.fst)).and
    ((id.fst.snd.beq id.snd.snd.snd.fst).or (id.fst.snd.beq id.snd.snd.snd.snd))

include hR hN in
theorem runTubeSideSegments (vertical : Bool) {h lo hi : W → ℤ} (hh : IsPolyTimeFun h)
    (hlo : IsPolyTimeFun lo) (hhi : IsPolyTimeFun hi) :
    IsPolyTimeFun fun w => sideSegments (R w) vertical (h w) (lo w) (hi w) := by
  have hpt : ∀ {V : Type} [BitCoded V] {g x : V → ℤ}, IsPolyTimeFun g → IsPolyTimeFun x →
      IsPolyTimeFun fun v => linePoint vertical (g v) (x v) := by
    intro V _ g x hg hx
    cases vertical
    · exact hx.pair hg
    · exact hg.pair hx
  have hP := runTubePlanes hN
  have hmem : ∀ {V : Type} [BitCoded V] {w : V → W} {g x : V → ℤ}, IsPolyTimeFun w →
      IsPolyTimeFun g → IsPolyTimeFun x → IsPolyTimeFun fun v =>
        (corners (R (w v))).contains (linePoint vertical (g v) (x v)) := by
    intro V _ u g x hu hg hx
    exact (((runTubeCorners hR hN).comp hu).any
      (p := fun v (c : ℤ × ℤ) => decide (c = linePoint vertical (g v) (x v)))
      (id.snd.beq ((hpt hg hx).comp id.fst))).congr fun v => by rw [Bool.eq_iff_iff]; simp
  refine flatMap (g := fun w x => ((planes (R w)).filter fun x' =>
      decide (lo w ≤ x) && decide (x < x') && decide (x' ≤ hi w) &&
        (corners (R w)).contains (linePoint vertical (h w) x) &&
        (corners (R w)).contains (linePoint vertical (h w) x') &&
        (planes (R w)).all fun z => !(decide (x < z) && decide (z < x')) ||
          !((corners (R w)).contains (linePoint vertical (h w) z))).map
      fun x' => (linePoint vertical (h w) x, linePoint vertical (h w) x')) hP ?_
  refine map (g := fun (q : W × ℤ) x' =>
      (linePoint vertical (h q.1) q.2, linePoint vertical (h q.1) x'))
    ((hP.comp id.fst).filter (p := fun (q : W × ℤ) x' =>
      decide (lo q.1 ≤ q.2) && decide (q.2 < x') && decide (x' ≤ hi q.1) &&
        (corners (R q.1)).contains (linePoint vertical (h q.1) q.2) &&
        (corners (R q.1)).contains (linePoint vertical (h q.1) x') &&
        (planes (R q.1)).all fun z => !(decide (q.2 < z) && decide (z < x')) ||
          !((corners (R q.1)).contains (linePoint vertical (h q.1) z))) ?_)
    ((hpt (hh.comp id.fst.fst) id.fst.snd).pair (hpt (hh.comp id.fst.fst) id.snd))
  refine ((((((hlo.comp id.fst.fst).intLE id.fst.snd).and (id.fst.snd.intLT id.snd)).and
    (id.snd.intLE (hhi.comp id.fst.fst))).and
      (hmem id.fst.fst (hh.comp id.fst.fst) id.fst.snd)).and
        (hmem id.fst.fst (hh.comp id.fst.fst) id.snd)).and ?_
  exact all (p := fun (q : (W × ℤ) × ℤ) z => !(decide (q.1.2 < z) && decide (z < q.2)) ||
      !((corners (R q.1.1)).contains (linePoint vertical (h q.1.1) z))) (hP.comp id.fst.fst)
    (((id.fst.fst.snd.intLT id.snd).and (id.snd.intLT id.fst.snd)).not.or
      (hmem id.fst.fst.fst (hh.comp id.fst.fst.fst) id.snd).not)

include hR hN in
theorem runTubeRimSegments {B : W → Block} (hB : IsPolyTimeFun B) :
    IsPolyTimeFun fun w => rimSegments (R w) (B w) :=
  (((runTubeSideSegments hR hN false hB.snd.snd.fst hB.fst hB.snd.fst).append
    (runTubeSideSegments hR hN false hB.snd.snd.snd hB.fst hB.snd.fst)).append
    (runTubeSideSegments hR hN true hB.fst hB.snd.snd.fst hB.snd.snd.snd)).append
    (runTubeSideSegments hR hN true hB.snd.fst hB.snd.snd.fst hB.snd.snd.snd)

include hR hN in
theorem runTubeCornerNumber {p : W → ℤ × ℤ} (hp : IsPolyTimeFun p) :
    IsPolyTimeFun fun w => cornerNumber (R w) (p w) :=
  (runTubeBlocks hR hN).listLength.add ((runTubeCorners hR hN).idxOf hp)

include hR hN in
theorem runTubePoleVertex : IsPolyTimeFun fun w => poleVertex (R w) :=
  (const 8).mul ((runTubeBlocks hR hN).listLength.add (runTubeCorners hR hN).listLength)

theorem runTubeLevelVertex {v k : W → ℕ} (hv : IsPolyTimeFun v) (hk : IsPolyTimeFun k) :
    IsPolyTimeFun fun w => levelVertex (v w) (k w) :=
  ((const 8).mul hv).add hk

/-- Four numbers as a list. -/
theorem quad {x y z u : W → ℕ} (hx : IsPolyTimeFun x) (hy : IsPolyTimeFun y)
    (hz : IsPolyTimeFun z) (hu : IsPolyTimeFun u) :
    IsPolyTimeFun fun w => [x w, y w, z w, u w] :=
  hx.cons (hy.cons (hz.cons (hu.cons (const []))))

include hR hN in
theorem runTubeBlockTriangles {B : W → Block} (hB : IsPolyTimeFun B) :
    IsPolyTimeFun fun w => blockTriangles (R w) (B w) :=
  map (g := fun w (s : (ℤ × ℤ) × (ℤ × ℤ)) =>
      ((blocks (R w)).idxOf (B w), cornerNumber (R w) s.1, cornerNumber (R w) s.2))
    (runTubeRimSegments hR hN hB)
    ((((runTubeBlocks hR hN).idxOf hB).comp id.fst).pair
      ((runTubeCornerNumber (hR.comp id.fst) (hN.comp id.fst) id.snd.fst).pair
        (runTubeCornerNumber (hR.comp id.fst) (hN.comp id.fst) id.snd.snd)))

theorem runTubePrism {t : W → ℕ × ℕ × ℕ} {k : W → ℕ} (ht : IsPolyTimeFun t)
    (hk : IsPolyTimeFun k) : IsPolyTimeFun fun w => prism (t w) (k w) := by
  have a₀ : IsPolyTimeFun fun w => levelVertex (t w).1 (k w) := runTubeLevelVertex ht.fst hk
  have b₀ : IsPolyTimeFun fun w => levelVertex (t w).2.1 (k w) := runTubeLevelVertex ht.snd.fst hk
  have c₀ : IsPolyTimeFun fun w => levelVertex (t w).2.2 (k w) := runTubeLevelVertex ht.snd.snd hk
  have a₁ : IsPolyTimeFun fun w => levelVertex (t w).1 (k w + 1) :=
    runTubeLevelVertex ht.fst hk.succ
  have b₁ : IsPolyTimeFun fun w => levelVertex (t w).2.1 (k w + 1) :=
    runTubeLevelVertex ht.snd.fst hk.succ
  have c₁ : IsPolyTimeFun fun w => levelVertex (t w).2.2 (k w + 1) :=
    runTubeLevelVertex ht.snd.snd hk.succ
  have h := (quad a₀ a₁ b₁ c₁).cons ((quad a₀ b₀ b₁ c₁).cons ((quad a₀ b₀ c₀ c₁).cons
    (const ([] : List (List ℕ)))))
  exact h.congr fun w => by rw [prism]

include hR hN in
theorem runTubePrismTetrahedra : IsPolyTimeFun fun w => prismTetrahedra (R w) := by
  have hlevel : IsPolyTimeFun fun q : (W × Block) × ℕ => (levels (R q.1.1)).getD q.2 0 :=
    (((runTubeLevels hN).comp id.fst.fst).getElem? id.snd |>.getD (const 0)).congr
      fun q => (List.getD_eq_getElem?_getD).symm
  have hB : IsPolyTimeFun fun q : (W × Block) × ℕ => q.1.2 := id.fst.snd
  have hcell : IsPolyTimeFun fun q : (W × Block) × ℕ =>
      !cellInTube (R q.1.1) q.1.2.1 q.1.2.2.2.1 ((levels (R q.1.1)).getD q.2 0) :=
    (runTubeCellInTube (hR.comp id.fst.fst) hB.fst hB.snd.snd.fst hlevel).not
  have hks := (const (List.range 7)).filter (p := fun (q : W × Block) (k : ℕ) =>
    !cellInTube (R q.1) q.2.1 q.2.2.2.1 ((levels (R q.1)).getD k 0)) hcell
  have htri : IsPolyTimeFun fun q : (W × Block) × ℕ => blockTriangles (R q.1.1) q.1.2 :=
    runTubeBlockTriangles (hR.comp id.fst.fst) (hN.comp id.fst.fst) hB
  have hpr : IsPolyTimeFun fun q : (W × Block) × ℕ =>
      (blockTriangles (R q.1.1) q.1.2).flatMap fun t => prism t q.2 :=
    flatMap (g := fun (q : (W × Block) × ℕ) (t : ℕ × ℕ × ℕ) => prism t q.2) htri
      (runTubePrism id.snd id.fst.snd)
  have hin := flatMap (g := fun (q : W × Block) (k : ℕ) =>
    (blockTriangles (R q.1) q.2).flatMap fun t => prism t k) hks hpr
  have h := flatMap (g := fun w (B : Block) =>
    ((List.range 7).filter fun k => !cellInTube (R w) B.1 B.2.2.1 ((levels (R w)).getD k 0)).flatMap
      fun k => (blockTriangles (R w) B).flatMap fun t => prism t k) (runTubeBlocks hR hN) hin
  exact h.congr fun w => by rw [prismTetrahedra]

/-- Two tetrahedra with a common last vertex over each triangle of each block. -/
theorem runTubeCones {bs : W → List Block} {T : W → Block → List (ℕ × ℕ × ℕ)} {p : W → ℕ}
    (hbs : IsPolyTimeFun bs) (hT : IsPolyTimeFun fun q : W × Block => T q.1 q.2)
    (hp : IsPolyTimeFun p) :
    IsPolyTimeFun fun w => (bs w).flatMap fun B => (T w B).flatMap fun t =>
      [[levelVertex t.1 0, levelVertex t.2.1 0, levelVertex t.2.2 0, p w],
        [levelVertex t.1 7, levelVertex t.2.1 7, levelVertex t.2.2 7, p w]] := by
  have ht : IsPolyTimeFun fun q : (W × Block) × (ℕ × ℕ × ℕ) => q.2 := id.snd
  have hrow := fun k : ℕ => quad (runTubeLevelVertex ht.fst (const k))
    (runTubeLevelVertex ht.snd.fst (const k)) (runTubeLevelVertex ht.snd.snd (const k))
    (hp.comp id.fst.fst)
  exact hbs.flatMap (g := fun w B => (T w B).flatMap fun t =>
      [[levelVertex t.1 0, levelVertex t.2.1 0, levelVertex t.2.2 0, p w],
        [levelVertex t.1 7, levelVertex t.2.1 7, levelVertex t.2.2 7, p w]])
    (hT.flatMap (g := fun (q : W × Block) t =>
      [[levelVertex t.1 0, levelVertex t.2.1 0, levelVertex t.2.2 0, p q.1],
        [levelVertex t.1 7, levelVertex t.2.1 7, levelVertex t.2.2 7, p q.1]])
      ((hrow 0).cons ((hrow 7).cons (const []))))

include hR hN in
theorem runTubeCapCone : IsPolyTimeFun fun w => capCone (R w) := by
  have h := runTubeCones (bs := fun w => blocks (R w)) (T := fun w B => blockTriangles (R w) B)
    (p := fun w => poleVertex (R w)) (runTubeBlocks hR hN)
    (runTubeBlockTriangles (hR.comp id.fst) (hN.comp id.fst) id.snd) (runTubePoleVertex hR hN)
  exact h.congr fun w => by rw [capCone]

include hR hN in
theorem runTubeSideCone : IsPolyTimeFun fun w => sideCone (R w) := by
  have hI : IsPolyTimeFun fun w => (boxRadius (R w) : ℤ) := hN.intCast
  have hw : IsPolyTimeFun fun q : (W × (ℤ × ℤ) × (ℤ × ℤ)) × ℕ => q.1.1 := id.fst.fst
  have hk : IsPolyTimeFun fun q : (W × (ℤ × ℤ) × (ℤ × ℤ)) × ℕ => q.2 := id.snd
  have h₁ : IsPolyTimeFun fun q : (W × (ℤ × ℤ) × (ℤ × ℤ)) × ℕ =>
      cornerNumber (R q.1.1) q.1.2.1 :=
    runTubeCornerNumber (hR.comp hw) (hN.comp hw) id.fst.snd.fst
  have h₂ : IsPolyTimeFun fun q : (W × (ℤ × ℤ) × (ℤ × ℤ)) × ℕ =>
      cornerNumber (R q.1.1) q.1.2.2 :=
    runTubeCornerNumber (hR.comp hw) (hN.comp hw) id.fst.snd.snd
  have hpole : IsPolyTimeFun fun q : (W × (ℤ × ℤ) × (ℤ × ℤ)) × ℕ => poleVertex (R q.1.1) :=
    (runTubePoleVertex hR hN).comp hw
  have hrows := (quad (runTubeLevelVertex h₁ hk) (runTubeLevelVertex h₁ hk.succ)
      (runTubeLevelVertex h₂ hk.succ) hpole).cons
    ((quad (runTubeLevelVertex h₁ hk) (runTubeLevelVertex h₂ hk)
      (runTubeLevelVertex h₂ hk.succ) hpole).cons (const []))
  have hin := flatMap (g := fun (q : W × (ℤ × ℤ) × (ℤ × ℤ)) (k : ℕ) =>
      [[levelVertex (cornerNumber (R q.1) q.2.1) k,
          levelVertex (cornerNumber (R q.1) q.2.1) (k + 1),
          levelVertex (cornerNumber (R q.1) q.2.2) (k + 1), poleVertex (R q.1)],
        [levelVertex (cornerNumber (R q.1) q.2.1) k, levelVertex (cornerNumber (R q.1) q.2.2) k,
          levelVertex (cornerNumber (R q.1) q.2.2) (k + 1), poleVertex (R q.1)]])
    (const (List.range 7)) hrows
  have h := flatMap (g := fun w (s : (ℤ × ℤ) × (ℤ × ℤ)) => (List.range 7).flatMap fun k =>
      [[levelVertex (cornerNumber (R w) s.1) k, levelVertex (cornerNumber (R w) s.1) (k + 1),
          levelVertex (cornerNumber (R w) s.2) (k + 1), poleVertex (R w)],
        [levelVertex (cornerNumber (R w) s.1) k, levelVertex (cornerNumber (R w) s.2) k,
          levelVertex (cornerNumber (R w) s.2) (k + 1), poleVertex (R w)]])
    (runTubeRimSegments hR hN (hI.intNeg.pair (hI.pair (hI.intNeg.pair hI)))) hin
  exact h.congr fun w => by rw [sideCone]

include hR hN in
theorem runTubeTetrahedra : IsPolyTimeFun fun w => RunTube.tetrahedra (R w) :=
  (((runTubePrismTetrahedra hR hN).append (runTubeCapCone hR hN)).append
    (runTubeSideCone hR hN)).congr fun w => by rw [RunTube.tetrahedra]

omit hR hN in
/-- The faces of the triangulation of the exterior of computed runs, whose coordinates a number
in unary bounds. -/
theorem runTubeFaceList (hR : IsPolyTimeFun R) (hM : IsPolyTimeFun M)
    (hb : ∀ w, coordBound (R w) ≤ M w) : IsPolyTimeFun fun w => faceList (R w) := by
  have hN : IsPolyTimeFun fun w => boxRadius (R w) :=
    ((const 2).mul (runTubeCoordBound hR hM hb)).add (const 4)
  have hK := (runTubePoleVertex hR hN).succ
  have hts := runTubeTetrahedra hR hN
  have hU : IsPolyTimeFun fun w => usedNumbers (poleVertex (R w) + 1) (RunTube.tetrahedra (R w)) :=
    (hK.listRange.filter
      (p := fun w v => (RunTube.tetrahedra (R w)).any fun t => t.any fun x => decide (x = v))
      ((hts.comp id.fst).any (p := fun (q : W × ℕ) t => t.any fun x => decide (x = q.2))
        (id.snd.any (p := fun (q : (W × ℕ) × List ℕ) x => decide (x = q.1.2))
          (id.snd.beq id.fst.fst.snd)))).congr fun w => by
      refine List.filter_congr fun v _ => ?_
      rw [Bool.eq_iff_iff]
      simp
  have hlen : ∀ w, ∀ t ∈ RunTube.tetrahedra (R w), t.length = 4 := by
    intro w t ht
    simp only [RunTube.tetrahedra, prismTetrahedra, capCone, sideCone, prism, List.mem_append,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (⟨B, -, k, -, s, -, rfl | rfl | rfl⟩ | ⟨B, -, s, -, rfl | rfl⟩) |
      ⟨s, -, k, -, rfl | rfl⟩ <;> rfl
  have hsub : IsPolyTimeFun fun w => (RunTube.tetrahedra (R w)).flatMap List.sublists :=
    (flatMap (g := fun (_ : W) (t : List ℕ) => (t.take 4).sublists) hts
      (id.snd.sublistsTake 4)).congr fun w => List.flatMap_congr fun t ht => by
        rw [List.take_of_length_le (hlen w t ht).le]
  refine hU.listLength.pair ?_
  refine map (g := fun w (l : List ℕ) =>
      l.map (usedNumbers (poleVertex (R w) + 1) (RunTube.tetrahedra (R w))).idxOf)
    (hsub.filter (p := fun _ (l : List ℕ) => !l.isEmpty) ?_) ?_
  · exact id.snd.head?.isSome.congr fun q => by cases q.2 <;> rfl
  · exact map (g := fun (q : W × List ℕ) x =>
      (usedNumbers (poleVertex (R q.1) + 1) (RunTube.tetrahedra (R q.1))).idxOf x) id.snd
      ((hU.comp id.fst.fst).idxOf id.snd)

end Canon.Complexity.IsPolyTimeFun
