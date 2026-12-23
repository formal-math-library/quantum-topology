/-
The values of two webs which differ in a box at the wall by a picture and straight strands.
-/
import Canon.Lemmas.Skein.SLnCounit.ColouredPoints
import Canon.Lemmas.Skein.SLnCounit.WallDrawings
import Canon.Lemmas.Skein.SLnCounit.WallSplit
import Canon.Lemmas.Skein.SLnCounit.WallStrandPictures
import Canon.Lemmas.Skein.SLnCounit.WebValue

/-!
# A picture at the wall against straight strands

Two webs agree outside a box at the wall, the first is a picture there, the second straight
strands.  If the column shows the picture as a diagram with the value of `P`, then the value of
the first is an entry of a morphism followed by an insertion of `P`, and the values of the
second, with any states in the box, are the entries of that morphism.

## Main results

* `Skein.SLnCounit.IsWallDrawing.inside_eq`: a picture without vertex, resolved.
* `Skein.SLnCounit.exists_wall_insertion`: the insertion.
-/

open CategoryTheory Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {v : Rˣ} {n : ℕ} [NeZero n] {r ρ : ℝ}

/-- A picture without vertex, resolved, is the picture and has no square. -/
theorem IsWallDrawing.inside_eq {N : Net n} {F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {m : ℕ} {a : Fin m → ℝ} {k : Fin m → Bool} {γ : Reading N} {D : Drawing N} {C : Choice N}
    {η : ℝ} (hD : IsWallDrawing r ρ F ∅ a k γ D C) (hS : IsWallSize v r ρ γ D C η)
    (hF : ∀ z ∈ F, z.1 ∈ wallBox r ρ ∧ z.1.2.2 ≤ 1 / 2)
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) :
    {z ∈ resolvedPoints D C η | z.1.2.2 ≤ 1 / 2 ∧ z.1 ∈ wallBox r ρ} = F ∧
      {p ∈ T.figure.2 | ∀ x, p.1 x ∈ wallBox r ρ} = ∅ := by
  obtain ⟨δ, rv, hf⟩ := hS.fits
  have hnone : ∀ x c, N.attach x = .inr c → D.reading.pos x ∉ wallBox r ρ := fun x c hx hB =>
    (hD.vertex x c hx hB).1
  have key : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), z.1.2.2 ≤ 1 / 2 →
      z.1 ∈ wallBox r ρ → (z ∈ resolvedPoints D C η ↔ z ∈ F) := fun z hz hzB => by
    rw [hf.mem_resolvedPoints_iff_framedPoints hz fun x c hx => Or.inr fun u hu =>
      ⟨fun e => hnone x c hx ((hS.piece x u hu).1.1 (e ▸ hzB)),
        fun e => hnone x c hx ((hS.piece x u hu).2.1 (e ▸ hzB))⟩, hD.framed_iff z hzB]
    exact and_iff_left fun x c hx _ u hu e =>
      absurd ((hS.piece x u ⟨hu.1, hu.2.le⟩).2.1 (e ▸ hzB)) (hnone x c hx)
  refine ⟨Set.ext fun z => ⟨fun ⟨h1, h2, h3⟩ => (key z h2 h3).1 h1,
    fun h => ⟨(key z (hF z h).2 (hF z h).1).2 h, (hF z h).2, (hF z h).1⟩⟩, ?_⟩
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨hp, hall⟩ := hp
  rw [couponFigure_eq v hT] at hp
  obtain ⟨c, rfl⟩ := hp
  have hq : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  exact hnone (N.legEquiv c 0).1 c (N.legEquiv c 0).2 ((hS.square c _ hq).1 (hall ⟨_, hq⟩))

omit [NeZero n] in
/-- The framed points of a web in the box are in the box, below the top. -/
theorem mem_of_cubeFrames_box {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    (hF : {z ∈ cubeFrames W | z.1 ∈ wallBox r ρ} = F) :
    ∀ z ∈ F, z.1 ∈ wallBox r ρ ∧ z.1.2.2 ≤ 1 / 2 := fun z hz => by
  obtain ⟨⟨y, -, hy⟩, hzB⟩ := hF.symm.subset hz
  exact ⟨hzB, hy ▸ cubeCoord_level_le y.1⟩

variable (v) in
omit [NeZero n] in
/-- **Straight strands with their collars in the column**: a diagram of the value `1`. -/
theorem exists_plainPart {Z : ℝ → ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) {m : ℕ} {a w : Fin m → ℝ} (ha : StrictMono a)
    (habs : ∀ i, |a i| < ρ) (hw : ∀ i, w i ∈ Ioo (0 : ℝ) 1) (hmono : StrictMono w)
    (hwa : ∀ i, w i = 1 / 2 + 5 / 12 * a i) (k : Fin m → Bool) :
    ∃ W : Diagram (endRow (R := R) (n := n) v k w hw hmono) (endRow v k w hw hmono),
      (W.figure.map (squeeze false)).map (column r ρ Z) = lowFigure v (⋃ i,
        (strandSet r (a i) (a i) (k i) ∪ collarSet r (a i) (1 / 2 + w i / 4) (k i))) ∧
      W.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow isCentred_endRow = 𝟙 _ := by
  have hd : IsWallData ρ a a w := ⟨habs, fun i => ((habs i).trans hρ.2).le, hw, ha.injective,
    ha.injective, hmono.injective⟩
  have h0 : ∀ i, (hd.lanes hr hr' hρ hZ).pos i 0 = (1 / 2, w i) := fun i => by
    rw [hd.lanes_zero, hwa]
  have h1 : ∀ i, (hd.lanes hr hr' hρ hZ).pos i 1 = (1 / 2, w i) := fun i =>
    hd.lanes_one hr hr' hρ hZ i
  obtain ⟨W, hW⟩ := (colouredPoints (R := R) (n := n) v (hd.lanes hr hr' hρ hZ) k).exists_diagram
    (endRow v k w hw hmono) (endRow v k w hw hmono) (boundary_colouredPoints v _ k h0)
    (boundary_colouredPoints v _ k h1)
  refine ⟨W, hd.map_colouredPoints hr hr' hρ hZ k W hW, ?_⟩
  rw [presentedVal_colouredPoints_of_ordered _ k
    (fun t => hd.lanes_strictMono hr hr' hρ hZ ha ha hmono t) h0 h1 hW, eqToHom_refl]

omit [NeZero n] in
/-- Webs which agree outside a box and are one picture in it have the same framed points. -/
theorem frames_eq_of_agreeOutside {W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {B : Set (ℝ × ℝ × ℝ)} (h : W.AgreeOutside (cubeCoord ⁻¹' B) W')
    (hF : {z ∈ cubeFrames W | z.1 ∈ B} = {z ∈ cubeFrames W' | z.1 ∈ B})
    (hV : cubeCoord '' W.vertices ∩ B = cubeCoord '' W'.vertices ∩ B) :
    W.frames = W'.frames ∧ W.vertices = W'.vertices := by
  have hinj : Function.Injective cubeFrame := fun z z' e => by
    obtain ⟨p, x, y⟩ := z
    obtain ⟨p', x', y'⟩ := z'
    simp only [cubeFrame, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    obtain rfl := injective_cubeCoord e1
    rw [injective_cubeDeriv p e2, injective_cubeDeriv p e3]
  constructor
  · ext z
    by_cases hz : cubeCoord z.1 ∈ B
    · have : ∀ X : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
          z ∈ X.frames ↔ cubeFrame z ∈ {z ∈ cubeFrames X | z.1 ∈ B} := fun X =>
        ⟨fun h => ⟨mem_image_of_mem _ h, hz⟩, fun h => hinj.mem_set_image.1 h.1⟩
      rw [this, this, hF]
    · have e := Set.ext_iff.1 h.1 z
      exact ⟨fun h' => (e.1 ⟨h', hz⟩).1, fun h' => (e.2 ⟨h', hz⟩).1⟩
  · ext p
    by_cases hp : cubeCoord p ∈ B
    · have : ∀ X : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
          p ∈ X.vertices ↔ cubeCoord p ∈ cubeCoord '' X.vertices ∩ B := fun X =>
        ⟨fun h => ⟨mem_image_of_mem _ h, hp⟩, fun h => injective_cubeCoord.mem_set_image.1 h.1⟩
      rw [this, this, hV]
    · have e := Set.ext_iff.1 h.2.1 p
      exact ⟨fun h' => (e.1 ⟨h', hp⟩).1, fun h' => (e.2 ⟨h', hp⟩).1⟩

variable (v) in
/-- **A picture at the wall against straight strands.**  The column shows the picture, at all small
sizes, as a diagram whose value is that of a diagram drawn in the middle of a row, with the
property `Q`.  Then the value of the first web is an entry of an insertion of a morphism with the
property after another morphism, which gives the values of all restatings of the second. -/
theorem exists_wall_insertion {Z : ℝ → ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z)
    {W : Fin 2 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hag : ∀ i j, (W i).AgreeOutside (cubeCoord ⁻¹' wallBox r ρ) (W j))
    {F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {V : Set (ℝ × ℝ × ℝ)}
    {m m' : ℕ} {a : Fin m → ℝ} {a' : Fin m' → ℝ} {k : Fin m → Bool} {k' : Fin m' → Bool}
    {w : Fin m → ℝ} {w' : Fin m' → ℝ} (hw : ∀ i, w i ∈ Ioo (0 : ℝ) 1)
    (hw' : ∀ i, w' i ∈ Ioo (0 : ℝ) 1) (hmono : StrictMono w) (hmono' : StrictMono w')
    (hwa' : ∀ i, w' i = 1 / 2 + 5 / 12 * a' i)
    (hpic : IsBoxPicture r ρ F V a k) (ha' : StrictMono a') (habs' : ∀ j, |a' j| < ρ)
    (hF : {z ∈ cubeFrames (W 0) | z.1 ∈ wallBox r ρ} = F)
    (hF' : {z ∈ cubeFrames (W 1) | z.1 ∈ wallBox r ρ} =
      ⋃ j, strandSet r (a' j) (a' j) (k' j))
    (hV : cubeCoord '' (W 0).vertices ∩ wallBox r ρ = V)
    (hV' : cubeCoord '' (W 1).vertices ∩ wallBox r ρ = ∅)
    {s : Fin m → Fin n} {s' : Fin m' → Fin n}
    (hT : ∀ q, cubeCoord '' (W 0).states q ∩ wallBox r ρ =
      {p | ∃ j, s j = q ∧ p = wallEnd r (a j)})
    (hT' : ∀ q, cubeCoord '' (W 1).states q ∩ wallBox r ρ =
      {p | ∃ j, s' j = q ∧ p = wallEnd r (a' j)})
    (hfar : ∀ i q, ∀ p ∈ cubeCoord '' (W i).states q, p ∉ wallBox r ρ → r ≤ |p.1 - 1 / 2|)
    {Q : ((endRow (R := R) (n := n) v k' w' hw' hmono').evalObj ⟶
      (endRow (R := R) (n := n) v k w hw hmono).evalObj) → Prop}
    (hpart : ∀ {N : Net n} {γ : Reading N} {D : Drawing N} {C : Choice N} {η : ℝ}
      {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)},
      IsWallDrawing r ρ F V a k γ D C → IsWallSize v r ρ γ D C η → 0 < η → 16 * η ^ 2 ≤ r →
      T.shape = resolvedShape v D C η →
      ∃ P P' D₀ : Diagram (endRow (R := R) (n := n) v k' w' hw' hmono') (endRow v k w hw hmono),
        Q (P.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow isCentred_endRow) ∧
        D₀.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow isCentred_endRow =
          P'.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow isCentred_endRow ∧
        P.figure.map middleTop = (P'.figure.map (squeeze true)).map (column r ρ Z) ∧
        ((D₀.figure.map (squeeze false)).map (column r ρ Z)).1 = (lowFigure v
          ({z ∈ resolvedPoints D C η | z.1.2.2 ≤ 1 / 2 ∧ z.1 ∈ wallBox r ρ} ∪
            ⋃ j, collarSet r (a j) (1 / 2 + w j / 4) (k j))).1 ∧
        ((D₀.figure.map (squeeze false)).map (column r ρ Z)).2 =
          (fun p => (squeeze false ∘ p.1, p.2)) '' {p ∈ T.figure.2 | ∀ x, p.1 x ∈ wallBox r ρ}) :
    ∃ (kl kr : ℕ) (L U : List (Fin n)) (B₁ C₁ : VectorCat R n v)
      (G : (∅ : Boundary (VectorCat R n v)).evalObj ⟶ B₁) (M : B₁ ⟶ C₁)
      (P : (endRow (R := R) (n := n) v k' w' hw' hmono').evalObj ⟶
        (endRow (R := R) (n := n) v k w hw hmono).evalObj),
      L.length = kl ∧ U.length = kr ∧ Q P ∧ IsInsertion M P kl kr ∧
      webVal v (W 0) = entry (G ≫ M) [] (L ++ (List.ofFn s ++ U)) ∧
      ∀ (X : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) (t : Fin m' → Fin n),
        X.frames = (W 1).frames → X.vertices = (W 1).vertices →
        (∀ q, cubeCoord '' X.states q \ wallBox r ρ =
          cubeCoord '' (W 0).states q \ wallBox r ρ) →
        (∀ q, cubeCoord '' X.states q ∩ wallBox r ρ =
          {p | ∃ j, t j = q ∧ p = wallEnd r (a' j)}) →
        webVal v X = entry G [] (L ++ (List.ofFn t ++ U)) := by
  classical
  set B := wallBox r ρ
  set F' := ⋃ j, strandSet r (a' j) (a' j) (k' j)
  -- the drawings
  have hpic' : IsBoxPicture r ρ F' ∅ a' k' := isBoxPicture_iUnion_strandSet hr ha' habs'
  obtain ⟨N, γ, σ, D, C, hpres, hdraw, hagD, hev⟩ := exists_wallDrawings v hr hρ hag
    (F := ![F, F']) (V := ![V, ∅]) (m := ![m, m'])
    (a := Fin.cons a (Fin.cons a' fun i => i.elim0))
    (k := Fin.cons k (Fin.cons k' fun i => i.elim0))
    (Fin.forall_fin_two.2 ⟨hpic, hpic'⟩) (Fin.forall_fin_two.2 ⟨hF, hF'⟩)
    (Fin.forall_fin_two.2 ⟨hV, hV'⟩)
    (s := Fin.cons s (Fin.cons s' fun i => i.elim0)) (Fin.forall_fin_two.2 ⟨hT, hT'⟩) hfar
  have hD0 : IsWallDrawing r ρ F V a k (γ 0) (D 0) (C 0) := hdraw 0
  have hD1 : IsWallDrawing r ρ F' ∅ a' k' (γ 1) (D 1) (C 1) := hdraw 1
  -- a small size
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ 16 * η ^ 2 ≤ r := by
    refine (eventually_nhdsWithin_of_forall fun η hη => hη).and
      (Eventually.filter_mono nhdsWithin_le_nhds ?_)
    exact ((continuous_const.mul (continuous_pow 2)).continuousAt.eventually_lt continuousAt_const
      (by simpa using hr)).mono fun η h => h.le
  obtain ⟨η, ⟨hη, hη'⟩, hsize, hout⟩ := (hsmall.and hev).exists
  obtain ⟨δ, rv, hf⟩ := (hsize 0).fits
  obtain ⟨δ', rv', hf'⟩ := (hsize 1).fits
  obtain ⟨T, hTs⟩ := hf.exists_diagram v
  obtain ⟨T', hTs'⟩ := hf'.exists_diagram v
  -- the column
  obtain ⟨P, P', D₀, hQ, hval, hP, hin, hin₂⟩ := hpart hD0 (hsize 0) hη hη' hTs
  obtain ⟨W₁, hW₁, hW₁val⟩ := exists_plainPart (R := R) (n := n) v hr hr' hρ hZ ha' habs' hw'
    hmono' hwa' k'
  obtain ⟨hF₁, hS₁⟩ := hD1.inside_eq (hsize 1) (mem_of_cubeFrames_box hF') hTs'
  obtain ⟨kl, kr, e, e', hb, hb', hsL, hsR, B₁, C₁, G, M, hM, hG0, hG1⟩ := exists_exchange hr hr'
    hρ hZ hf hf' (hagD 0 1) (hagD 1 0) hD0.ends hD1.ends hpic.strictMono ha'
    (fun j => (hpic.abs_lt j).le) (fun j => (habs' j).le) (hsize 0).small (hsize 1).small hTs hTs'
    P P' D₀ W₁ hW₁val hval hP hin hin₂
    (by rw [hW₁, hF₁, ← iUnion_union_distrib])
    (by rw [hW₁, lowFigure_snd, hS₁, image_empty])
    (fun z hz hz' => ⟨hout 0 1 z hz hz', hout 1 0 z hz hz'⟩)
    (fun p hp => (hsize 0).square_or hTs hp) (fun p hp => (hsize 1).square_or hTs' hp)
    (fun p hp => (hsize 0).mem_figure_snd_iff (hsize 1) hD0.good hD1.good (hagD 0 1) (hagD 1 0)
      hTs hTs' p hp)
  set eL : Fin kl → Fin (N 0).ends := fun i => Fin.cast e (Fin.castAdd _ i) with heL
  set eR : Fin kr → Fin (N 0).ends := fun i => Fin.cast e (Fin.natAdd kl (Fin.natAdd m i))
    with heR
  have hmid : ∀ j, σ 0 (Fin.cast e (Fin.natAdd kl (Fin.castAdd kr j))) = s j := fun j => by
    have hp := (hb.middle j).1
    rw [hD0.pos_eq] at hp
    have hjB : wallEnd r (a j) ∈ B := by
      obtain ⟨-, hjB⟩ := (hT (s j)).symm.subset ⟨j, rfl, rfl⟩
      exact hjB
    obtain ⟨j', hj', he⟩ := (hT _).subset
      ⟨(hpres 0).mem_states_iff.2 ⟨_, rfl, hp⟩, hjB⟩
    obtain rfl : j = j' := hpic.strictMono.injective (mul_left_cancel₀ hr.ne'
      (add_left_cancel (congrArg Prod.fst he)))
    exact hj'.symm
  refine ⟨kl, kr, List.ofFn fun i => σ 0 (eL i), List.ofFn fun i => σ 0 (eR i), B₁, C₁, G, M, _,
    List.length_ofFn, List.length_ofFn, hQ, hM, ?_, fun X t hXf hXv hXo hXi => ?_⟩
  · rw [webVal_eq v (hpres 0), ← (hsize 0).value, hG0]
    congr 1
    rw [List.ofFn_congr e.symm (σ 0), ← Fin.append_castAdd_natAdd (f := fun i =>
      σ 0 (Fin.cast e.symm.symm i)), List.ofFn_fin_append,
      ← Fin.append_castAdd_natAdd (f := fun i : Fin (m + kr) =>
        σ 0 (Fin.cast e.symm.symm (Fin.natAdd kl i))), List.ofFn_fin_append]
    simp only [hmid]
    rfl
  -- another statings of the second web
  set σ' : Fin (N 1).ends → Fin n := fun i =>
    Fin.append (fun i => σ 0 (eL i)) (Fin.append t fun i => σ 0 (eR i)) (Fin.cast e'.symm i)
    with hσ'
  have hX : (γ 1).Presents σ' X := (hpres 1).restate hXf hXv fun q p => by
    have hfarL : ∀ i, (γ 0).pos ((N 0).freeEnd (eL i)) ∉ B := fun i =>
      notMem_wallBox_of_far hr hρ.2 (by
        rw [← hD0.pos_eq, le_abs]
        right
        linarith [hb.left i])
    have hfarR : ∀ i, (γ 0).pos ((N 0).freeEnd (eR i)) ∉ B := fun i =>
      notMem_wallBox_of_far hr hρ.2 (by
        rw [← hD0.pos_eq, le_abs]
        left
        linarith [hb.right i])
    have hL : ∀ i, (γ 1).pos ((N 1).freeEnd (Fin.cast e' (Fin.castAdd _ i))) =
        (γ 0).pos ((N 0).freeEnd (eL i)) := fun i => by
      rw [← hD0.pos_eq, ← hD1.pos_eq]
      exact (hsL i).1
    have hR : ∀ i, (γ 1).pos ((N 1).freeEnd (Fin.cast e' (Fin.natAdd kl (Fin.natAdd m' i)))) =
        (γ 0).pos ((N 0).freeEnd (eR i)) := fun i => by
      rw [← hD0.pos_eq, ← hD1.pos_eq]
      exact (hsR i).1
    have hMid : ∀ j, (γ 1).pos ((N 1).freeEnd
        (Fin.cast e' (Fin.natAdd kl (Fin.castAdd kr j)))) = wallEnd r (a' j) := fun j => by
      rw [← hD1.pos_eq]
      exact (hb'.middle j).1
    constructor
    · intro hp
      by_cases hpB : p ∈ B
      · obtain ⟨j, hj, rfl⟩ := (hXi q).subset ⟨hp, hpB⟩
        exact ⟨_, by simp [hσ', hj], hMid j⟩
      · obtain ⟨i, hi, hip⟩ := (hpres 0).mem_states_iff.1 ((hXo q).subset ⟨hp, hpB⟩).1
        obtain ⟨i, rfl⟩ : ∃ i', Fin.cast e i' = i := ⟨Fin.cast e.symm i, by simp⟩
        revert hi hip
        refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
          <;> intro hi hip
        · exact ⟨Fin.cast e' (Fin.castAdd _ i), by simp [hσ', ← hi, eL], (hL i).trans hip⟩
        · refine absurd ?_ hpB
          rw [← hip, ← hD0.pos_eq, (hb.middle i).1]
          exact ((hT (s i)).symm.subset ⟨i, rfl, rfl⟩).2
        · exact ⟨Fin.cast e' (Fin.natAdd kl (Fin.natAdd m' i)), by simp [hσ', ← hi, eR],
            (hR i).trans hip⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i', Fin.cast e' i' = i := ⟨Fin.cast e'.symm i, by simp⟩
      revert hi
      refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
        <;> intro hi
      · rw [hL]
        refine ((hXo q).symm.subset ⟨(hpres 0).mem_states_iff.2 ⟨_, ?_, rfl⟩, hfarL i⟩).1
        simpa [hσ'] using hi
      · rw [hMid]
        refine ((hXi q).symm.subset ⟨i, ?_, rfl⟩).1
        simpa [hσ'] using hi
      · rw [hR]
        refine ((hXo q).symm.subset ⟨(hpres 0).mem_states_iff.2 ⟨_, ?_, rfl⟩, hfarR i⟩).1
        simpa [hσ'] using hi
  rw [webVal_eq v hX, ← (hsize 1).value, hG1]
  congr 1
  rw [List.ofFn_congr e'.symm σ']
  simp [hσ', List.ofFn_fin_append]

end Skein.SLnCounit

end
