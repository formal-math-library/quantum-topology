/-
Two drawings which agree outside a box at the wall, with their tops in three blocks.
-/
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.Skein.SLnCounit.ShiftedPoints
import Canon.Lemmas.Skein.SLnCounit.WallBlocks
import Canon.Lemmas.Skein.SLnCounit.WallExchange
import Canon.Lemmas.Skein.SLnCounit.WallInside
import Canon.Lemmas.Skein.SLnCounit.WallPictureFrames

/-!
# The exchange for drawings

The end points of a resolved drawing are led to a row of three: those below the box, those in it
and those above it.  Retracted to the lower half, the drawing has in the column what it has in the
box, and the collars over the box.  For two drawings which agree outside the box, the value of
the first is then that of the second followed by a morphism that acts on the middle of the row.

## Main results

* `Skein.SLnCounit.Fits.exists_shiftedBlocks`: the diagram with the row of three on top.
* `Skein.SLnCounit.exists_exchange`: the exchange.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ) {r ρ : ℝ} {Z : ℝ → ℝ}

/-- A point up to the level `1/2`, retracted below, is in the column when it is in the box. -/
theorem squeeze_mem_column_iff (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≤ 1 / 2) :
    squeeze false p ∈ column r ρ Z '' Icc 0 1 ↔ p ∈ wallBox r ρ := by
  have hw : (level false + p.2.2) / 2 = p.2.2 / 2 := by simp [level]
  rw [mem_column_image_iff_of_le hr hr' hρ hZ (by simp only [squeeze, hw]; linarith)]
  simp only [squeeze, hw]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, by linarith⟩, fun ⟨h1, h2, h3⟩ => ⟨by linarith, h1, h2⟩⟩

/-- The part of the figure of framed points over a set. -/
theorem lowFigure_fst_inter (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)))
    (K : Set (ℝ × ℝ × ℝ)) :
    {z | z ∈ (lowFigure (R := R) (n := n) v S).1 ∧ z.1 ∈ K} =
      (lowFigure v {z ∈ S | squeeze false z.1 ∈ K}).1 := by
  ext z
  constructor
  · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hK⟩
    exact ⟨_, ⟨w, ⟨hw, hK⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, ⟨hw, hK⟩, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hK⟩

variable {v}

/-- In the upper half the column carries vertical ribbons to the middle of a row of three. -/
theorem map_middleTop_cylinder (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) {m : ℕ} {k : Fin m → Bool} {w : Fin m → ℝ}
    {hw : ∀ i, w i ∈ Ioo (0 : ℝ) 1} {hmono : StrictMono w} :
    (endRow (R := R) (n := n) v k w hw hmono).cylinder.map middleTop =
      ((endRow (R := R) (n := n) v k w hw hmono).cylinder.map (squeeze true)).map
        (column r ρ Z) := by
  refine map_middleTop_of_planar hr hr' hρ hZ (γ := fun i t => (1 / 2, w i, t))
    (σ := fun i => outward (k i)) (X := fun _ => colour v) ?_
    (fun i => ((differentiable_const _).prodMk
      ((differentiable_const _).prodMk differentiable_id)))
    (fun i t ht => ⟨rfl, ht.1⟩) (fun p hp => absurd hp (Set.notMem_empty p))
  have hd : ∀ i t, deriv (fun t : ℝ => ((1 / 2 : ℝ), w i, t)) t = (0, 0, 1) := fun i t =>
    ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv
  ext z
  simp only [Boundary.cylinder, mem_iUnion, mem_ofPred_eq, curveFigure, curveFigureOn,
    hd, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, zero_add, add_zero]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, t, ht, x, hx, b, hb, c, rfl⟩
    exact ⟨i, t, ht, x, hx, b, hb, c, by simp⟩
  · rintro ⟨i, t, ht, x, hx, b, hb, c, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, t, ht, x, hx, b, hb, c, by simp⟩

/-- A diagram can be read as one between equal boundaries. -/
theorem exists_diagram_of_eq {A A' B B' : Boundary (VectorCat R n v)} (eA : A = A') (eB : B = B')
    (hA : A.IsCentred) (hA' : A'.IsCentred) (hB : B.IsCentred) (hB' : B'.IsCentred)
    (T : Diagram A B) :
    ∃ T' : Diagram A' B', T'.figure = T.figure ∧ ∀ a b,
      entry (T'.presentedVal (VectorCat.isRibbon_twist v) hA' hB') a b =
        entry (T.presentedVal (VectorCat.isRibbon_twist v) hA hB) a b := by
  subst eA eB
  exact ⟨T, rfl, fun _ _ => rfl⟩

/-- The row of no point is the empty boundary. -/
theorem endRow_elim0_eq_empty :
    endRow (R := R) (n := n) v (Fin.elim0 : Fin 0 → Bool) Fin.elim0 (fun i => i.elim0)
        (fun i => i.elim0) = Boundary.empty :=
  Boundary.eq_of_pts_eq (by simp [endRow, Boundary.empty])

variable [NeZero n] {N N' : Net n} {D : Drawing N} {C : Choice N} {D' : Drawing N'}
  {C' : Choice N'} {η δ δ' : ℝ} {rv : Fin N.vertices → ℝ} {rv' : Fin N'.vertices → ℝ}

/-- The places of a row of three blocks, the middle at `w`. -/
def blockPlaces (kl kr : ℕ) {m : ℕ} (w : Fin m → ℝ) : Fin (kl + (m + kr)) → ℝ :=
  pairPlaces (slot kl) (pairPlaces w (slot kr))

omit [NeZero n] in
/-- The places of the middle are in the block, those of the sides outside. -/
theorem blockPlaces_spec {kl kr m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, w j ∈ Ioo (0 : ℝ) 1) :
    (∀ i, blockPlaces kl kr w (Fin.castAdd _ i) ∉ Icc (1 / 2 : ℝ) (3 / 4)) ∧
    (∀ j, blockPlaces kl kr w (Fin.natAdd kl (Fin.castAdd kr j)) = 1 / 2 + w j / 4 ∧
      1 / 2 + w j / 4 ∈ Icc (1 / 2 : ℝ) (3 / 4)) ∧
    ∀ i, blockPlaces kl kr w (Fin.natAdd kl (Fin.natAdd m i)) ∉ Icc (1 / 2 : ℝ) (3 / 4) := by
  refine ⟨fun i h => ?_, fun j => ⟨?_, ?_, ?_⟩, fun i h => ?_⟩
  · simp only [blockPlaces, pairPlaces, Fin.append_left] at h
    linarith [h.1, (slot_mem kl i).2]
  · simp only [blockPlaces, pairPlaces, Fin.append_right, Fin.append_left]
    ring
  · linarith [(hw j).1]
  · linarith [(hw j).2]
  · simp only [blockPlaces, pairPlaces, Fin.append_right] at h
    linarith [h.2, (slot_mem kr i).1]

namespace Fits

/-- **The resolved drawing with a row of three on top**: the blocks of its end points. -/
theorem exists_shiftedBlocks (h : Fits D C η δ rv) {kl kr m : ℕ} (e : kl + (m + kr) = N.ends)
    {kL : Fin kl → Bool} {k : Fin m → Bool} {kR : Fin kr → Bool}
    (hL : ∀ i, (N.freeEnd (Fin.cast e (Fin.castAdd _ i))).2 = kL i)
    (hM : ∀ j, (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.castAdd kr j)))).2 = k j)
    (hR : ∀ i, (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.natAdd m i)))).2 = kR i)
    {w : Fin m → ℝ} (hw : ∀ j, w j ∈ Ioo (0 : ℝ) 1) (hmono : StrictMono w)
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) :
    ∃ T₁ : Diagram (∅ : Boundary (VectorCat R n v))
      ((endRow v kL (slot kl) (slot_mem kl) (strictMono_slot kl)).tensor
        ((endRow v k w hw hmono).tensor
          (endRow v kR (slot kr) (slot_mem kr) (strictMono_slot kr)))),
      (T₁.figure.map (squeeze false)).1 = (lowFigure v
        ({z ∈ resolvedPoints D C η | z.1.2.2 ≤ 1 / 2} ∪
          ⋃ i, endCollarSet D η (fun i => blockPlaces kl kr w (Fin.cast e.symm i)) i)).1 ∧
      T₁.figure.2 = T.figure.2 ∧
      ∀ a b, entry (T₁.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
        (isCentred_endRow.tensor (isCentred_endRow.tensor isCentred_endRow))) a b =
          entry (shapeVal v D C η) a b := by
  set q : Fin N.ends → ℝ := fun i => blockPlaces kl kr w (Fin.cast e.symm i)
  have hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1 := fun i =>
    pairPlaces_mem (slot_mem kl) (pairPlaces_mem hw (slot_mem kr)) _
  have hqmono : StrictMono q := (strictMono_pairPlaces (slot_mem kl) (strictMono_slot kl)
    (pairPlaces_mem hw (slot_mem kr)) (strictMono_pairPlaces hw hmono (slot_mem kr)
      (strictMono_slot kr))).comp (Fin.cast_strictMono _)
  obtain ⟨Δ, T₀, hΔ, hlow, hcol, hfig, hval⟩ := h.exists_shifted v hq hqmono hT
  have hdir : ∀ i, Fin.append kL (Fin.append k kR) i = (N.freeEnd (Fin.cast e i)).2 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
      simp [hL, hM, hR]
  have hbd : endRow (R := R) (n := n) v (fun i => (N.freeEnd i).2) q hq hqmono =
      (endRow (n := n) v kL (slot kl) (slot_mem kl) (strictMono_slot kl)).tensor
        ((endRow v k w hw hmono).tensor
          (endRow v kR (slot kr) (slot_mem kr) (strictMono_slot kr))) := by
    rw [endRow_tensor, endRow_tensor]
    refine Boundary.eq_of_pts_eq (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast e.symm i, by simp [hdir, q, blockPlaces]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast e i, by simp [hdir, q, blockPlaces]⟩
  obtain ⟨T₁, hfig₁, hval₁⟩ := exists_diagram_of_eq rfl hbd Boundary.isCentred_empty
    Boundary.isCentred_empty isCentred_endRow
    (isCentred_endRow.tensor (isCentred_endRow.tensor isCentred_endRow)) T₀
  rw [h.shifted_figure v hT hΔ hlow hcol] at hfig
  refine ⟨T₁, ?_, ?_, fun a b => (hval₁ a b).trans (hval a b)⟩
  · rw [hfig₁, hfig]
    rfl
  · rw [hfig₁, hfig]

end Fits

/-- **The exchange for drawings.**  Two drawings agree outside the box and have in it ends of the
heights `a` and `a'`.  In the column the first consists of a diagram of the value of `P'` and the
second of one of the value `1`.  Then the entries of the first are those of the second followed by
an insertion of `P`. -/
theorem exists_exchange (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) (hf : Fits D C η δ rv) (hf' : Fits D' C' η δ' rv')
    (hag : D.AgreesOutside (wallBox r ρ) C D' C') (hag' : D'.AgreesOutside (wallBox r ρ) C' D C)
    {m m' : ℕ} {a : Fin m → ℝ} {a' : Fin m' → ℝ} {k : Fin m → Bool} {k' : Fin m' → Bool}
    (hE : HasWallEnds D r a k) (hE' : HasWallEnds D' r a' k') (ha : StrictMono a)
    (ha' : StrictMono a') (haρ : ∀ j, |a j| ≤ ρ) (haρ' : ∀ j, |a' j| ≤ ρ)
    (hsmall : ∀ i, η * |(D.away (N.freeEnd i)).1| < r * (1 - ρ))
    (hsmall' : ∀ i, η * |(D'.away (N'.freeEnd i)).1| < r * (1 - ρ))
    {w : Fin m → ℝ} {w' : Fin m' → ℝ} {hw : ∀ j, w j ∈ Ioo (0 : ℝ) 1}
    {hw' : ∀ j, w' j ∈ Ioo (0 : ℝ) 1} {hmono : StrictMono w} {hmono' : StrictMono w'}
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η)
    {T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N')}
    (hT' : T'.shape = resolvedShape v D' C' η)
    (P P' D₀ : Diagram (endRow (R := R) (n := n) v k' w' hw' hmono') (endRow v k w hw hmono))
    (W : Diagram (endRow (R := R) (n := n) v k' w' hw' hmono') (endRow v k' w' hw' hmono'))
    (hW : W.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow isCentred_endRow = 𝟙 _)
    (hval : D₀.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow isCentred_endRow =
      P'.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow isCentred_endRow)
    (hP : P.figure.map middleTop = (P'.figure.map (squeeze true)).map (column r ρ Z))
    (hin : ((D₀.figure.map (squeeze false)).map (column r ρ Z)).1 = (lowFigure v
      ({z ∈ resolvedPoints D C η | z.1.2.2 ≤ 1 / 2 ∧ z.1 ∈ wallBox r ρ} ∪
        ⋃ j, collarSet r (a j) (1 / 2 + w j / 4) (k j))).1)
    (hin₂ : ((D₀.figure.map (squeeze false)).map (column r ρ Z)).2 =
      (fun p => (squeeze false ∘ p.1, p.2)) '' {p ∈ T.figure.2 | ∀ x, p.1 x ∈ wallBox r ρ})
    (hin' : ((W.figure.map (squeeze false)).map (column r ρ Z)).1 = (lowFigure v
      ({z ∈ resolvedPoints D' C' η | z.1.2.2 ≤ 1 / 2 ∧ z.1 ∈ wallBox r ρ} ∪
        ⋃ j, collarSet r (a' j) (1 / 2 + w' j / 4) (k' j))).1)
    (hin₂' : ((W.figure.map (squeeze false)).map (column r ρ Z)).2 =
      (fun p => (squeeze false ∘ p.1, p.2)) '' {p ∈ T'.figure.2 | ∀ x, p.1 x ∈ wallBox r ρ})
    (hout : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), z.1 ∉ wallBox r ρ → z.1.2.2 ≤ 1 / 2 →
      (z ∈ resolvedPoints D C η ↔ z ∈ resolvedPoints D' C' η))
    (hsq : ∀ p ∈ T.figure.2, (∀ x, p.1 x ∈ wallBox r ρ) ∨ ∀ x, p.1 x ∉ wallBox r ρ)
    (hsq' : ∀ p ∈ T'.figure.2, (∀ x, p.1 x ∈ wallBox r ρ) ∨ ∀ x, p.1 x ∉ wallBox r ρ)
    (hout₂ : ∀ p : (unitSquare → ℝ × ℝ × ℝ) × Arrow (VectorCat R n v),
      (∀ x, p.1 x ∉ wallBox r ρ) → (p ∈ T.figure.2 ↔ p ∈ T'.figure.2)) :
    ∃ (kl kr : ℕ) (e : kl + (m + kr) = N.ends) (e' : kl + (m' + kr) = N'.ends),
      HasBlocks D r a k e ∧ HasBlocks D' r a' k' e' ∧
      (∀ i, SameEnd D D' (N.freeEnd (Fin.cast e (Fin.castAdd _ i)))
        (N'.freeEnd (Fin.cast e' (Fin.castAdd _ i)))) ∧
      (∀ i, SameEnd D D' (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.natAdd m i))))
        (N'.freeEnd (Fin.cast e' (Fin.natAdd kl (Fin.natAdd m' i))))) ∧
      ∃ (B₁ C₁ : VectorCat R n v) (G : (∅ : Boundary (VectorCat R n v)).evalObj ⟶ B₁)
        (M : B₁ ⟶ C₁),
        IsInsertion M (P.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow
          isCentred_endRow) kl kr ∧
        (∀ x y, entry (shapeVal v D C η) x y = entry (G ≫ M) x y) ∧
        ∀ x y, entry (shapeVal v D' C' η) x y = entry G x y := by
  obtain ⟨kl, kr, e, e', hb, hb', hsL, hsR⟩ := hag.exists_blocks hag' hf.good hf'.good hr hρ.2 hE
    hE' ha (fun j => (haρ j).trans_lt hρ.2) ha' fun j => (haρ' j).trans_lt hρ.2
  refine ⟨kl, kr, e, e', hb, hb', hsL, hsR, ?_⟩
  set kL : Fin kl → Bool := fun i => (N.freeEnd (Fin.cast e (Fin.castAdd _ i))).2
  set kR : Fin kr → Bool := fun i => (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.natAdd m i)))).2
  obtain ⟨T₁, hT₁, hT₁₂, hval₁⟩ := hf.exists_shiftedBlocks (kL := kL) (k := k) (kR := kR) e
    (fun i => rfl) (fun j => (hb.middle j).2.1) (fun i => rfl) hw hmono hT
  obtain ⟨T₂, hT₂, hT₂₂, hval₂⟩ := hf'.exists_shiftedBlocks (kL := kL) (k := k') (kR := kR) e'
    (fun i => (hsL i).2.1) (fun j => (hb'.middle j).2.1) (fun i => (hsR i).2.1) hw' hmono' hT'
  have hX : (endRow (R := R) (n := n) v k' w' hw' hmono').IsCentred := isCentred_endRow
  have hY : (endRow (R := R) (n := n) v k w hw hmono).IsCentred := isCentred_endRow
  set K := column r ρ Z '' Icc 0 1
  -- the collars
  set q : Fin N.ends → ℝ := fun i => blockPlaces kl kr w (Fin.cast e.symm i) with hqdef
  set q' : Fin N'.ends → ℝ := fun i => blockPlaces kl kr w' (Fin.cast e'.symm i) with hqdef'
  have hmid : ∀ {M : Net n} {E : Drawing M} {F : Choice M} {δ₀ : ℝ} {rw₀ : Fin M.vertices → ℝ}
      {l : ℕ} {b : Fin l → ℝ} {d : Fin l → Bool} {u : Fin l → ℝ} {f : kl + (l + kr) = M.ends},
      Fits E F η δ₀ rw₀ → HasBlocks E r b d f → (∀ j, |b j| ≤ ρ) → (∀ j, u j ∈ Ioo (0 : ℝ) 1) →
      (∀ i, η * |(E.away (M.freeEnd i)).1| < r * (1 - ρ)) →
      {z ∈ {z ∈ resolvedPoints E F η | z.1.2.2 ≤ 1 / 2} ∪
          ⋃ i, endCollarSet E η (fun i => blockPlaces kl kr u (Fin.cast f.symm i)) i |
          squeeze false z.1 ∈ K} =
        {z ∈ resolvedPoints E F η | z.1.2.2 ≤ 1 / 2 ∧ z.1 ∈ wallBox r ρ} ∪
          ⋃ j, collarSet r (b j) (1 / 2 + u j / 4) (d j) := by
    intro M E F δ₀ rw₀ l b d u f hE₀ hbl hbρ hu hsm
    obtain ⟨hqL, hqM, hqR⟩ := blockPlaces_spec (kl := kl) (kr := kr) hu
    have hcs : ∀ j, endCollarSet E η (fun i => blockPlaces kl kr u (Fin.cast f.symm i))
        (Fin.cast f (Fin.natAdd kl (Fin.castAdd kr j))) =
        collarSet r (b j) (1 / 2 + u j / 4) (d j) := fun j => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hbl.middle j
      rw [hE₀.endCollarSet_eq_collarSet h1 h3 h4 h5, h2]
      simp [(hqM j).1]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨hz | hz, hK⟩
      · exact Or.inl ⟨hz.1, hz.2, (squeeze_mem_column_iff hr hr' hρ hZ hz.2).1 hK⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        obtain ⟨i, rfl⟩ : ∃ i', Fin.cast f i' = i := ⟨Fin.cast f.symm i, by simp⟩
        revert hi
        refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
        · rintro ⟨t, ht, hp, -⟩
          refine absurd (hp ▸ hK) (hE₀.squeeze_endCollar_notMem_column hr hr' hρ hZ ?_ (hsm _)
            (by simpa using hqL i) ht.2)
          rw [le_abs]
          right
          linarith [hbl.left i]
        · intro hi
          rw [hcs] at hi
          exact Or.inr (mem_iUnion.2 ⟨i, hi⟩)
        · rintro ⟨t, ht, hp, -⟩
          refine absurd (hp ▸ hK) (hE₀.squeeze_endCollar_notMem_column hr hr' hρ hZ ?_ (hsm _)
            (by simpa using hqR i) ht.2)
          rw [le_abs]
          left
          linarith [hbl.right i]
    · rintro (⟨h1, h2, h3⟩ | hz)
      · exact ⟨Or.inl ⟨h1, h2⟩, (squeeze_mem_column_iff hr hr' hρ hZ h2).2 h3⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        refine ⟨Or.inr (mem_iUnion.2 ⟨_, (hcs j).symm ▸ hj⟩), ?_⟩
        obtain ⟨t, ht, hp, -⟩ := hj
        rw [hp]
        exact squeeze_collarCurve_mem hr hr' hρ hZ (hbρ j) (hqM j).2 ht
  -- the squares
  have hlev : ∀ {M : Net n} {E : Drawing M} {F : Choice M} {δ₀ : ℝ} {rw₀ : Fin M.vertices → ℝ}
      {U : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v M)},
      Fits E F η δ₀ rw₀ → U.shape = resolvedShape v E F η → ∀ p ∈ U.figure.2, ∀ x,
      (squeeze false (p.1 x) ∈ K ↔ p.1 x ∈ wallBox r ρ) := fun {M E F δ₀ rw₀ U} hE₀ hU p hp x =>
    squeeze_mem_column_iff hr hr' hρ hZ (hE₀.resolved_plaque_lt v hU hp x).le
  have hsquares : ∀ {M : Net n} {E : Drawing M} {F : Choice M} {δ₀ : ℝ}
      {rw₀ : Fin M.vertices → ℝ}
      {U : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v M)},
      Fits E F η δ₀ rw₀ → U.shape = resolvedShape v E F η →
      (∀ p ∈ U.figure.2, (∀ x, p.1 x ∈ wallBox r ρ) ∨ ∀ x, p.1 x ∉ wallBox r ρ) →
      {p | p ∈ (fun p => (squeeze false ∘ p.1, p.2)) '' U.figure.2 ∧
          (range p.1 ∩ K).Nonempty} =
        (fun p => (squeeze false ∘ p.1, p.2)) '' {p ∈ U.figure.2 | ∀ x, p.1 x ∈ wallBox r ρ} := by
    intro M E F δ₀ rw₀ U hE₀ hU hor
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨⟨p₀, hp₀, rfl⟩, _, ⟨x, rfl⟩, hx⟩
      refine ⟨p₀, ⟨hp₀, (hor p₀ hp₀).resolve_right fun hn => hn x ?_⟩, rfl⟩
      exact (hlev hE₀ hU p₀ hp₀ x).1 hx
    · rintro ⟨p₀, ⟨hp₀, hall⟩, rfl⟩
      have x : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact ⟨⟨p₀, hp₀, rfl⟩, _, ⟨x, rfl⟩, (hlev hE₀ hU p₀ hp₀ x).2 (hall x)⟩
  have hT₁s : (T₁.figure.map (squeeze false)).2 =
      (fun p => (squeeze false ∘ p.1, p.2)) '' T.figure.2 := by rw [← hT₁₂]; rfl
  have hT₂s : (T₂.figure.map (squeeze false)).2 =
      (fun p => (squeeze false ∘ p.1, p.2)) '' T'.figure.2 := by rw [← hT₂₂]; rfl
  -- the contents of the column
  obtain ⟨E₀, hE₀⟩ := D₀.exists_isStack
    (endRow (R := R) (n := n) v k w hw hmono).cylinderDiagram
  rw [Diagram.IsStack, Boundary.figure_cylinderDiagram] at hE₀
  obtain ⟨hS1, hS2⟩ := Figure.map_union (f := column r ρ Z) hE₀.1 hE₀.2
  have hE₀val : E₀.presentedVal (VectorCat.isRibbon_twist v) hX hY =
      W.presentedVal (VectorCat.isRibbon_twist v) hX hX ≫
        P'.presentedVal (VectorCat.isRibbon_twist v) hX hY := by
    rw [(show Diagram.IsStack D₀
        (endRow (R := R) (n := n) v k w hw hmono).cylinderDiagram E₀ by
        rwa [Diagram.IsStack, Boundary.figure_cylinderDiagram]).presentedVal_eq
        (hθ := VectorCat.isRibbon_twist v) hX hY hY,
      (isCentredEvaluation_presentedVal (VectorCat.isRibbon_twist v)).vertical hY
        (Boundary.isVertical_cylinderDiagram _), Category.comp_id, hW, Category.id_comp, hval]
  have hYcyl := map_middleTop_cylinder (R := R) (n := n) (v := v) (k := k) (w := w) (hw := hw)
    (hmono := hmono) hr hr' hρ hZ
  obtain ⟨M, hM, hMval⟩ := exists_insertion_of_column hr hr' hρ hZ Boundary.isCentred_empty
    isCentred_endRow isCentred_endRow hX hY P P' W E₀ T₁ T₂ hE₀val hP
    (by
      rw [hS1, hin, hT₁, lowFigure_fst_inter v, hmid hf hb haρ hw hsmall, hYcyl])
    (by
      rw [hS2, hin₂, hT₁s, hsquares hf hT hsq]
      simp [Figure.map, Boundary.cylinder])
    (by rw [hin', hT₂, lowFigure_fst_inter v, hmid hf' hb' haρ' hw' hsmall'])
    (by rw [hin₂', hT₂s, hsquares hf' hT' hsq'])
    (fun z hz => by
      rw [hT₁, hT₂]
      obtain ⟨hqL, -, hqR⟩ := blockPlaces_spec (kl := kl) (kr := kr) hw
      have heq : ∀ (i : Fin N.ends) (i' : Fin N'.ends), SameEnd D D' (N.freeEnd i)
          (N'.freeEnd i') → q i = q' i' → endCollarSet D η q i = endCollarSet D' η q' i' := by
        intro i i' ⟨h1, h2, h3, h4⟩ hqq
        have hc : endCollar D' η q' i' = endCollar D η q i := funext fun u => by
          simp only [endCollar, h1, h3, hqq]
        simp only [endCollarSet, hc, h2, h3, h4]
      have hL : ∀ i, q (Fin.cast e (Fin.castAdd _ i)) = q' (Fin.cast e' (Fin.castAdd _ i)) :=
        fun i => by simp [hqdef, hqdef', blockPlaces, pairPlaces]
      have hR : ∀ i, q (Fin.cast e (Fin.natAdd kl (Fin.natAdd m i))) =
          q' (Fin.cast e' (Fin.natAdd kl (Fin.natAdd m' i))) :=
        fun i => by simp [hqdef, hqdef', blockPlaces, pairPlaces]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨_, ⟨x, ?_, rfl⟩, rfl⟩
        rcases hx with ⟨h1, h2⟩ | hx
        · exact Or.inl ⟨(hout x (fun hB => hz ((squeeze_mem_column_iff hr hr' hρ hZ h2).2 hB))
            h2).1 h1, h2⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
          obtain ⟨i, rfl⟩ : ∃ i', Fin.cast e i' = i := ⟨Fin.cast e.symm i, by simp⟩
          revert hi
          refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
            <;> intro hi
          · exact Or.inr (mem_iUnion.2 ⟨_, heq _ _ (hsL i) (hL i) ▸ hi⟩)
          · refine absurd ?_ hz
            have hm := (hmid hf hb haρ hw hsmall).symm.subset (Or.inr (mem_iUnion.2 ⟨i, by
              obtain ⟨h1, h2, h3, h4, h5⟩ := hb.middle i
              rw [hf.endCollarSet_eq_collarSet h1 h3 h4 h5, h2] at hi
              simpa [hqdef, ((blockPlaces_spec (kl := kl) (kr := kr) hw).2.1 i).1] using hi⟩))
            exact hm.2
          · exact Or.inr (mem_iUnion.2 ⟨_, heq _ _ (hsR i) (hR i) ▸ hi⟩)
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨_, ⟨x, ?_, rfl⟩, rfl⟩
        rcases hx with ⟨h1, h2⟩ | hx
        · exact Or.inl ⟨(hout x (fun hB => hz ((squeeze_mem_column_iff hr hr' hρ hZ h2).2 hB))
            h2).2 h1, h2⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
          obtain ⟨i, rfl⟩ : ∃ i', Fin.cast e' i' = i := ⟨Fin.cast e'.symm i, by simp⟩
          revert hi
          refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
            <;> intro hi
          · exact Or.inr (mem_iUnion.2 ⟨_, (heq _ _ (hsL i) (hL i)).symm ▸ hi⟩)
          · refine absurd ?_ hz
            have hm := (hmid hf' hb' haρ' hw' hsmall').symm.subset (Or.inr (mem_iUnion.2 ⟨i, by
              obtain ⟨h1, h2, h3, h4, h5⟩ := hb'.middle i
              rw [hf'.endCollarSet_eq_collarSet h1 h3 h4 h5, h2] at hi
              simpa [hqdef', ((blockPlaces_spec (kl := kl) (kr := kr) hw').2.1 i).1] using hi⟩))
            exact hm.2
          · exact Or.inr (mem_iUnion.2 ⟨_, (heq _ _ (hsR i) (hR i)).symm ▸ hi⟩))
    (fun p hp => by
      rw [hT₁s, hT₂s]
      constructor
      · rintro ⟨p₀, hp₀, rfl⟩
        exact ⟨p₀, (hout₂ p₀ fun x hx =>
          disjoint_left.1 hp ⟨x, rfl⟩ ((hlev hf hT p₀ hp₀ x).2 hx)).1 hp₀, rfl⟩
      · rintro ⟨p₀, hp₀, rfl⟩
        exact ⟨p₀, (hout₂ p₀ fun x hx =>
          disjoint_left.1 hp ⟨x, rfl⟩ ((hlev hf' hT' p₀ hp₀ x).2 hx)).2 hp₀, rfl⟩)
  refine ⟨_, _, T₂.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
    (isCentred_endRow.tensor (hX.tensor isCentred_endRow)), M, ?_, fun x y => ?_,
    fun x y => (hval₂ x y).symm⟩
  · simpa [strandCount_endRow] using hM
  · rw [← hMval]
    exact (hval₁ x y).symm

end Skein.SLnCounit

end
