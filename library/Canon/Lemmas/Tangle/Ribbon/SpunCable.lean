/-
The class of a framed tangle of vertical strands in which a cable is turned about a vertical
axis, with the framing of the band of the cable.
-/
import Canon.Lemmas.Tangle.Ribbon.CableTurns
import Canon.Lemmas.Tangle.Ribbon.SlabSplit
import Canon.Lemmas.Tangle.Reframe
import Canon.Lemmas.Tangle.FramedTensorIsotopy

/-!
# A cable turned between vertical strands

A cable of vertical strands of the plane `y = 0` is turned rigidly about a vertical axis, between
vertical strands on its left and on its right that stay outside the cylinder swept by the
cable.

* `TangleB.Curve.spunPath`: the plane curve described by a strand of the turned cable.
* `FramedTangleB.IsSpunCollar`: below a height a framed tangle consists of vertical strands and
  of a turned cable framed by the normal vector of its band.
* `TangleB.FramedHom.isClassOf_tensor_twistWordAut_zpow_of_sets`: a framed tangle that consists
  of vertical strands with the framing `(0, -1, 0)` and of a cable between them turned `k` times,
  with the horizontal framing that turns with the cable, has the class of the `k`-th power of
  the twist of the word of the cable between the vertical strands of the two other words.
-/

open Set
open scoped ContDiff

namespace TangleB

namespace Curve

/-- The plane curve of a strand turned about the vertical axis over `(A, 0)` by the phase `φ`:
where the phase vanishes the strand stands over `(x, 0)`. -/
noncomputable def spunPath (A x : ℝ) (φ : ℝ → ℝ) (z : ℝ) : ℝ × ℝ :=
  (A + (x - A) * Real.cos (φ z), (x - A) * Real.sin (φ z))

/-- The velocity of a strand of a turned cable. -/
theorem hasDerivAt_spunPath (A x : ℝ) {φ : ℝ → ℝ} {z : ℝ} (hφ : DifferentiableAt ℝ φ z) :
    HasDerivAt (spunPath A x φ)
      (-((x - A) * Real.sin (φ z) * deriv φ z), (x - A) * Real.cos (φ z) * deriv φ z) z := by
  have h1 : HasDerivAt (fun z => A + (x - A) * Real.cos (φ z))
      (-((x - A) * Real.sin (φ z) * deriv φ z)) z := by
    exact (((hφ.hasDerivAt.cos).const_mul (x - A)).const_add A).congr_deriv (by ring)
  have h2 : HasDerivAt (fun z => (x - A) * Real.sin (φ z))
      ((x - A) * Real.cos (φ z) * deriv φ z) z := by
    exact ((hφ.hasDerivAt.sin).const_mul (x - A)).congr_deriv (by ring)
  exact h1.prodMk h2

/-- Where the phase `φ` is differentiable, the derivative of `spunPath A x φ` at `z` is the pair of
`-((x - A) * sin (φ z) * deriv φ z)` and `(x - A) * cos (φ z) * deriv φ z`. -/
theorem deriv_spunPath (A x : ℝ) {φ : ℝ → ℝ} {z : ℝ} (hφ : DifferentiableAt ℝ φ z) :
    deriv (spunPath A x φ) z =
      (-((x - A) * Real.sin (φ z) * deriv φ z), (x - A) * Real.cos (φ z) * deriv φ z) :=
  (hasDerivAt_spunPath A x hφ).deriv

/-- The points of a strand of a cable turned about the vertical axis over `(A, 0)` by the phase
`φ`, over the heights from `0` to `H`, each with the normal vector of the band of the cable: the
horizontal vector of angle `φ` together with the vertical component `(x - A) * φ'`. -/
def bandFrames (H A x : ℝ) (φ : ℝ → ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ z ∈ Icc (0 : ℝ) H, q = (((spunPath A x φ z).1, (spunPath A x φ z).2, z),
    (Real.sin (φ z), -Real.cos (φ z), (x - A) * deriv φ z))}

/-- A point of the graph over the heights up to `H` at a height up to `H'` is a point of the
graph over the heights up to `H'`. -/
theorem mem_graphRays_iff_of_le {H H' : ℝ} (h : H' ≤ H) (p : ℝ → ℝ × ℝ) (s : Bool)
    (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    q ∈ graphRays H' p s ↔ q ∈ graphRays H p s ∧ q.1.2.2 ≤ H' := by
  constructor
  · rintro ⟨z, hz, k, hk, rfl⟩
    exact ⟨⟨z, ⟨hz.1, hz.2.trans h⟩, k, hk, rfl⟩, hz.2⟩
  · rintro ⟨⟨z, hz, k, hk, rfl⟩, hle⟩
    exact ⟨z, ⟨hz.1, hle⟩, k, hk, rfl⟩

/-- For `H' ≤ H`, a pair lies in `graphFrames H' p θ` exactly when it lies in `graphFrames H p θ`
and its height is at most `H'`. -/
theorem mem_graphFrames_iff_of_le {H H' : ℝ} (h : H' ≤ H) (p : ℝ → ℝ × ℝ) (θ : ℝ → ℝ)
    (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    q ∈ graphFrames H' p θ ↔ q ∈ graphFrames H p θ ∧ q.1.2.2 ≤ H' := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, ⟨hz.1, hz.2.trans h⟩, rfl⟩, hz.2⟩
  · rintro ⟨⟨z, hz, rfl⟩, hle⟩
    exact ⟨z, ⟨hz.1, hle⟩, rfl⟩

end Curve

/-- A union over the members of a list is the union over its places. -/
theorem biUnion_mem_list_eq_iUnion_get {α β : Type*} (l : List α) (F : α → Set β) :
    ⋃ a ∈ l, F a = ⋃ i : Fin l.length, F (l.get i) := by
  ext q
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ha, hq⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
    exact ⟨i, hq⟩
  · rintro ⟨i, hq⟩
    exact ⟨l.get i, List.get_mem l i, hq⟩

namespace FramedHom

open RibbonCat

/-- **A cable turned between vertical strands.** Let a framed tangle in a box of height `H`
consist of vertical strands of the plane `y = 0` over the abscissas of the lists `Lc` and `Rc`,
with the framing `(0, -1, 0)`, and of the strands of a cable over the abscissas of the list
`cable` turned rigidly about the vertical axis over `(x₀, 0)`, by a phase that goes from `0` to
`k` full turns, with the horizontal framing that turns with the cable. If the abscissas of the
cable lie within `R` of `x₀` and those of `Lc` and `Rc` on the left and on the right of this
interval, then the class of the tangle is the `k`-th power of the twist of the word of the cable,
between the vertical strands of the words of `Lc` and of `Rc`. -/
theorem isClassOf_tensor_twistWordAut_zpow_of_sets {a c : ℕ} {X : FramedTangleB a c}
    {Lc cable Rc : List (ℝ × Bool)} {x₀ R H : ℝ} {φ : ℝ → ℝ} {k : ℤ}
    (hsort : (Lc ++ cable ++ Rc).Pairwise fun q q' => q.1 < q'.1)
    (hL : ∀ q ∈ Lc, 0 < q.1 ∧ q.1 < x₀ - R) (hC : ∀ q ∈ cable, |q.1 - x₀| < R)
    (hRc : ∀ q ∈ Rc, x₀ + R < q.1 ∧ q.1 < X.width) (hR : 0 < R) (hR1 : R ≤ 1) (hRx : R < x₀)
    (hxW : x₀ + R < X.width) (hH : 0 < H) (hh : X.height = H) (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : φ H = k * (2 * Real.pi))
    (hoc : X.toTangleB.orientedCarrier =
      (⋃ q ∈ Lc ++ Rc, Curve.graphRays H (fun _ => (q.1, 0)) q.2) ∪
        ⋃ q ∈ cable, Curve.graphRays H (Curve.spunPath x₀ q.1 φ) q.2)
    (hfr : X.framing =
      (⋃ q ∈ Lc ++ Rc, Curve.graphFrames H (fun _ => (q.1, 0)) fun _ => 0) ∪
        ⋃ q ∈ cable, Curve.graphFrames H (Curve.spunPath x₀ q.1 φ) φ) :
    (stacking.tensor (strands (Lc.map Prod.snd))
      (stacking.tensor (stacking.real (twistWordAut (cable.map Prod.snd) ^ k).hom)
        (strands (Rc.map Prod.snd)))).IsClassOf X := by
  obtain ⟨hsLC, hsR, -⟩ := List.pairwise_append.1 hsort
  obtain ⟨hsL, hsC, -⟩ := List.pairwise_append.1 hsLC
  have hgL := List.pairwise_iff_get.1 hsL
  have hgC := List.pairwise_iff_get.1 hsC
  have hgR := List.pairwise_iff_get.1 hsR
  -- the three braids of graphs
  have bL : IsGraphBraid (x₀ - R) H fun (i : Fin Lc.length) (_ : ℝ) => ((Lc.get i).1, (0 : ℝ)) :=
    { width_pos := by linarith
      height_pos := hH
      contDiff := fun _ => contDiff_const
      mem := fun i _ _ => ⟨(hL _ (List.get_mem Lc i)).1, (hL _ (List.get_mem Lc i)).2,
        by norm_num, by norm_num⟩
      bot := fun _ => rfl
      top := fun _ => rfl
      inj := fun i j _ _ e => by
        by_contra hij
        rcases lt_or_gt_of_ne hij with h | h
        · exact absurd (congrArg Prod.fst e) (hgL i j h).ne
        · exact absurd (congrArg Prod.fst e) (hgL j i h).ne' }
  have bR : IsGraphBraid (X.width - (x₀ + R)) H
      fun (i : Fin Rc.length) (_ : ℝ) => ((Rc.get i).1 - (x₀ + R), (0 : ℝ)) :=
    { width_pos := by linarith
      height_pos := hH
      contDiff := fun _ => contDiff_const
      mem := fun i _ _ => ⟨by linarith [(hRc _ (List.get_mem Rc i)).1],
        by linarith [(hRc _ (List.get_mem Rc i)).2], by norm_num, by norm_num⟩
      bot := fun _ => rfl
      top := fun _ => rfl
      inj := fun i j _ _ e => by
        by_contra hij
        have e' : (Rc.get i).1 - (x₀ + R) = (Rc.get j).1 - (x₀ + R) := congrArg Prod.fst e
        rcases lt_or_gt_of_ne hij with h | h
        · exact absurd e' (by linarith [hgR i j h] : (Rc.get i).1 - (x₀ + R) ≠ _)
        · exact absurd e' (by linarith [hgR j i h] : (Rc.get i).1 - (x₀ + R) ≠ _) }
  have cM : IsCableConfig (2 * R) R fun i : Fin cable.length => (cable.get i).1 - (x₀ - R) :=
    { width_pos := by linarith
      strictMono := fun i j hij => by
        show (cable.get i).1 - (x₀ - R) < (cable.get j).1 - (x₀ - R)
        linarith [hgC i j hij]
      lt_one := fun i => by
        have := hC _ (List.get_mem cable i)
        have e : (cable.get i).1 - (x₀ - R) - R = (cable.get i).1 - x₀ := by ring
        rw [e]
        exact this.trans_le hR1
      lt_left := fun i => by
        have := hC _ (List.get_mem cable i)
        have e : (cable.get i).1 - (x₀ - R) - R = (cable.get i).1 - x₀ := by ring
        rw [e]
        exact this
      lt_right := fun i => by
        have := hC _ (List.get_mem cable i)
        have e : (cable.get i).1 - (x₀ - R) - R = (cable.get i).1 - x₀ := by ring
        rw [e]
        linarith }
  have bM := cM.isGraphBraid_of_phase hH hφ h0 h1
  have fM : IsGraphFraming H fun _ : Fin cable.length => φ := isGraphFraming_of_phase hφ h0 h1
  -- their classes
  have kL : (strands (List.ofFn fun i : Fin Lc.length => (Lc.get i).2)).IsClassOf
      (FramedTangleB.graphBraid bL (isGraphFraming_zero H) fun i => (Lc.get i).2) := by
    have hS := isClassOf_strands_of_forall_mem_orientedCarrier
      (FramedTangleB.graphBraid_isBlackboard bL fun i => (Lc.get i).2) (fun q hq => by
        have hq' : q ∈ (bL.tangle fun i => (Lc.get i).2).orientedCarrier := hq
        rw [bL.orientedCarrier_tangle] at hq'
        obtain ⟨i, z, -, κ, -, rfl⟩ := mem_iUnion.1 hq'
        simp only [deriv_const, Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, mul_zero,
          and_self])
    have hb : (FramedTangleB.graphBraid bL (isGraphFraming_zero H)
        fun i => (Lc.get i).2).botWord = List.ofFn fun i : Fin Lc.length => (Lc.get i).2 :=
      bL.botWord_tangle_ofFn _ fun i j hij => hgL i j hij
    rwa [hb] at hS
  have kR : (strands (List.ofFn fun i : Fin Rc.length => (Rc.get i).2)).IsClassOf
      (FramedTangleB.graphBraid bR (isGraphFraming_zero H) fun i => (Rc.get i).2) := by
    have hS := isClassOf_strands_of_forall_mem_orientedCarrier
      (FramedTangleB.graphBraid_isBlackboard bR fun i => (Rc.get i).2) (fun q hq => by
        have hq' : q ∈ (bR.tangle fun i => (Rc.get i).2).orientedCarrier := hq
        rw [bR.orientedCarrier_tangle] at hq'
        obtain ⟨i, z, -, κ, -, rfl⟩ := mem_iUnion.1 hq'
        simp only [deriv_const, Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, mul_zero,
          and_self])
    have hb : (FramedTangleB.graphBraid bR (isGraphFraming_zero H)
        fun i => (Rc.get i).2).botWord = List.ofFn fun i : Fin Rc.length => (Rc.get i).2 :=
      bR.botWord_tangle_ofFn _ fun i j hij => by
        show (Rc.get i).1 - (x₀ + R) < (Rc.get j).1 - (x₀ + R)
        linarith [hgR i j hij]
    rwa [hb] at hS
  have kM := stacking.isClassOf_twistWordAut_zpow_spin k cM hφ h0 h1 bM fM
    fun i => (cable.get i).2
  -- the cable beside the strands on its right, and the strands on the left beside them
  have hMR := FramedTangleB.isTensor_tensor
    (FramedTangleB.graphBraid bM fM fun i => (cable.get i).2)
    (FramedTangleB.graphBraid bR (isGraphFraming_zero H) fun i => (Rc.get i).2) rfl
  have kMR := stacking.isClassOf_tensor kM kR hMR
  have eM : ∀ i : Fin cable.length,
      (fun z => spinStrands R (fun i : Fin cable.length => (cable.get i).1 - (x₀ - R))
        (fun _ => φ) i z + (x₀ - R, 0)) = Curve.spunPath x₀ (cable.get i).1 φ := by
    intro i
    funext z
    refine Prod.ext ?_ ?_
    · show R + ((cable.get i).1 - (x₀ - R) - R) * Real.cos (φ z) + (x₀ - R) =
        x₀ + ((cable.get i).1 - x₀) * Real.cos (φ z)
      ring
    · show ((cable.get i).1 - (x₀ - R) - R) * Real.sin (φ z) + 0 =
        ((cable.get i).1 - x₀) * Real.sin (φ z)
      ring
  have eR : ∀ i : Fin Rc.length,
      (fun z : ℝ => (fun _ : ℝ => ((Rc.get i).1 - (x₀ + R), (0 : ℝ))) z + (2 * R, 0) +
        (x₀ - R, 0)) = fun _ => ((Rc.get i).1, 0) := by
    intro i
    funext z
    refine Prod.ext ?_ ?_
    · show (Rc.get i).1 - (x₀ + R) + 2 * R + (x₀ - R) = (Rc.get i).1
      ring
    · show (0 : ℝ) + 0 + 0 = 0
      ring
  have split : ∀ {β : Type} (F : ℝ × Bool → Set β),
      ⋃ q ∈ Lc ++ Rc, F q = (⋃ i : Fin Lc.length, F (Lc.get i)) ∪
        ⋃ i : Fin Rc.length, F (Rc.get i) := by
    intro β F
    rw [← biUnion_mem_list_eq_iUnion_get, ← biUnion_mem_list_eq_iUnion_get]
    ext q
    simp only [mem_iUnion, mem_union, List.mem_append, exists_prop]
    constructor
    · rintro ⟨a, ha | ha, hq⟩
      · exact Or.inl ⟨a, ha, hq⟩
      · exact Or.inr ⟨a, ha, hq⟩
    · rintro (⟨a, ha, hq⟩ | ⟨a, ha, hq⟩)
      · exact ⟨a, Or.inl ha, hq⟩
      · exact ⟨a, Or.inr ha, hq⟩
  have hT : (FramedTangleB.graphBraid bL (isGraphFraming_zero H) fun i => (Lc.get i).2).IsTensor
      ((FramedTangleB.graphBraid bM fM fun i => (cable.get i).2).tensor
        (FramedTangleB.graphBraid bR (isGraphFraming_zero H) fun i => (Rc.get i).2) rfl) X := by
    refine ⟨⟨hMR.1.2.1.symm, hh, ?_, ?_⟩, ?_⟩
    · rw [hMR.1.2.2.1]
      show X.width = x₀ - R + (2 * R + (X.width - (x₀ + R)))
      ring
    · rw [hoc, hMR.1.2.2.2]
      show _ = (bL.tangle fun i => (Lc.get i).2).orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (x₀ - R, 0, 0), q.2)) ''
          ((bM.tangle fun i => (cable.get i).2).orientedCarrier ∪
            (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (2 * R, 0, 0), q.2)) ''
              (bR.tangle fun i => (Rc.get i).2).orientedCarrier)
      rw [bL.orientedCarrier_tangle, bM.orientedCarrier_tangle, bR.orientedCarrier_tangle,
        image_union, image_iUnion, image_iUnion, image_iUnion, split,
        biUnion_mem_list_eq_iUnion_get, union_assoc,
        union_comm (⋃ i : Fin Rc.length, Curve.graphRays H (fun _ => ((Rc.get i).1, 0))
          (Rc.get i).2)]
      congr 2
      · refine iUnion_congr fun i => ?_
        rw [Curve.image_graphRays_add, eM]
      · refine iUnion_congr fun i => ?_
        rw [Curve.image_graphRays_add, Curve.image_graphRays_add, eR]
    · rw [hfr, hMR.2]
      show _ = (FramedTangleB.graphBraid bL (isGraphFraming_zero H) fun i => (Lc.get i).2).framing ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (x₀ - R, 0, 0), q.2)) ''
          ((FramedTangleB.graphBraid bM fM fun i => (cable.get i).2).framing ∪
            (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (2 * R, 0, 0), q.2)) ''
              (FramedTangleB.graphBraid bR (isGraphFraming_zero H) fun i => (Rc.get i).2).framing)
      rw [FramedTangleB.framing_graphBraid, FramedTangleB.framing_graphBraid,
        FramedTangleB.framing_graphBraid, image_union, image_iUnion, image_iUnion, image_iUnion,
        split, biUnion_mem_list_eq_iUnion_get, union_assoc,
        union_comm (⋃ i : Fin Rc.length, Curve.graphFrames H (fun _ => ((Rc.get i).1, 0))
          fun _ => 0)]
      congr 2
      · refine iUnion_congr fun i => ?_
        rw [Curve.image_graphFrames_add, eM]
      · refine iUnion_congr fun i => ?_
        rw [Curve.image_graphFrames_add, Curve.image_graphFrames_add, eR]
  have key : ∀ l w r : List Bool, l = Lc.map Prod.snd → w = cable.map Prod.snd →
      r = Rc.map Prod.snd →
      (stacking.tensor (strands l) (stacking.tensor (stacking.real (twistWordAut w ^ k).hom)
        (strands r))).IsClassOf X →
      (stacking.tensor (strands (Lc.map Prod.snd))
        (stacking.tensor (stacking.real (twistWordAut (cable.map Prod.snd) ^ k).hom)
          (strands (Rc.map Prod.snd)))).IsClassOf X := by
    rintro l w r rfl rfl rfl h
    exact h
  have ofFn_snd : ∀ l : List (ℝ × Bool),
      (List.ofFn fun i : Fin l.length => (l.get i).2) = l.map Prod.snd := fun l =>
    (List.map_ofFn (f := l.get) (g := Prod.snd)).symm.trans
      (congrArg (List.map Prod.snd) (List.ofFn_get l))
  exact key _ _ _ (ofFn_snd Lc) (ofFn_snd cable) (ofFn_snd Rc)
    (stacking.isClassOf_tensor kL kMR hT)

end FramedHom

end TangleB

namespace FramedTangleB

open TangleB

/-- `T.IsSpunCollar Lc cable Rc x₀ R φ ζ₁`: below the height `ζ₁` the framed tangle `T` consists
of vertical strands of the plane `y = 0` over the abscissas of the lists `Lc` and `Rc`, with the
framing `(0, -1, 0)`, and of the strands of a cable over the abscissas of the list `cable`,
turned rigidly about the vertical axis over `(x₀, 0)` by the phase `φ` and framed by the normal
vector of the band of the cable. The second components of the entries say which strands are
directed downwards. The abscissas increase along the three lists; those of the cable lie
within `R` of `x₀`, those of `Lc` on the left and those of `Rc` on the right of this
interval. -/
structure IsSpunCollar {a c : ℕ} (T : FramedTangleB a c) (Lc cable Rc : List (ℝ × Bool))
    (x₀ R : ℝ) (φ : ℝ → ℝ) (ζ₁ : ℝ) : Prop where
  sorted : (Lc ++ cable ++ Rc).Pairwise fun q q' => q.1 < q'.1
  left_mem : ∀ q ∈ Lc, 0 < q.1 ∧ q.1 < x₀ - R
  cable_mem : ∀ q ∈ cable, |q.1 - x₀| < R
  right_mem : ∀ q ∈ Rc, x₀ + R < q.1 ∧ q.1 < T.width
  mem_iff : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ≤ ζ₁ →
    (q ∈ T.toTangleB.orientedCarrier ↔
      q ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphRays ζ₁ (fun _ => (b.1, 0)) b.2) ∪
        ⋃ b ∈ cable, Curve.graphRays ζ₁ (Curve.spunPath x₀ b.1 φ) b.2)
  frame_iff : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ≤ ζ₁ →
    (q ∈ T.framing ↔
      q ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphFrames ζ₁ (fun _ => (b.1, 0)) fun _ => 0) ∪
        ⋃ b ∈ cable, Curve.bandFrames ζ₁ x₀ b.1 φ)

end FramedTangleB
