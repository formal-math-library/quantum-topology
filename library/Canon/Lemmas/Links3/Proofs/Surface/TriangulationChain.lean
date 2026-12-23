import Canon.Lemmas.QuantumTrace.Components.FaceChain
import Canon.Lemmas.QuantumTrace.CrossTransverse
import Canon.Published3.Surface.TriangulationChain
import Canon.Published3.Surface.Witnesses.SquareIsotopy
import Canon.Surface.IdealTriangulation.Witnesses.FoldedDisc
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Chains of moves between ideal triangulations: the proofs' versions

The proofs on quantum traces join two ideal triangulations by steps that keep more data than the
official chains of moves do.

* `isFaceIsotopic_iff`: in the official isotopy with faces the sides of a face are compared by the
  edges on which they lie; in the proofs' isotopy the homeomorphism carries each side of a face into
  the corresponding side.  The two agree when no face has two sides on one edge.
  `isFaceIsotopic_folded`: they differ for the disc with a marked point on its boundary and one at
  its centre, which is one folded triangle, and its mirror image.
* `isFaceMoveChain_of_sides`: the proofs' sequences with faces are official chains with faces;
  `isFaceMoveChain_folded`: the converse fails, for the same two triangulations.
* `isMoveChain_of_sides`: the proofs' sequences, whose isotopies keep the cyclic order of the sides,
  are official chains; `isMoveChain_square`: the converse fails, for the square cut by a diagonal
  and its mirror image.
-/

open Set Topology

namespace Published3.Links.TriangulationChain

open Surface (idealTriangle)

section FaceIsotopic

variable {S : Type*} [TopologicalSpace S] {F E : Type*}
  {T T' : Surface.IdealTriangulation S F E} {σ : E ≃ E} {τ : F ≃ F} {r : F → Fin 3}

/-- Triangulations that are isotopic side by side are isotopic with their faces. -/
theorem isFaceIsotopic_of_sides (h : T.IsFaceIsotopic T' σ τ r) :
    Published3.IdealTriangulation.IsFaceIsotopic T T' σ τ := by
  obtain ⟨hside, g, hg, hedge, hface⟩ := h
  refine ⟨g, hg, hedge, fun f => ?_, fun f => ⟨r f, hside f⟩⟩
  obtain ⟨ψ, hψ, -⟩ := hface f
  ext s
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨ψ x, (hψ x).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨T.faceMap f (ψ.symm y), ⟨_, rfl⟩, by rw [hψ, Homeomorph.apply_symm_apply]⟩

/-- **Isotopy of triangulations with their faces.**  When no face of the triangulation has two
sides on one edge, isotopy with the faces is isotopy side by side, for some cyclic shifts of the
numbers of the sides. -/
theorem isFaceIsotopic_iff (hT : ∀ f, Function.Injective (T.side f)) :
    Published3.IdealTriangulation.IsFaceIsotopic T T' σ τ ↔
      ∃ r : F → Fin 3, T.IsFaceIsotopic T' σ τ r := by
  refine ⟨?_, fun ⟨r, h⟩ => isFaceIsotopic_of_sides h⟩
  rintro ⟨g, hg, hedge, hface, hside⟩
  choose r hr using hside
  refine ⟨r, hr, g, hg, hedge, fun f => ?_⟩
  have hT' : Function.Injective (T'.side (τ f)) := fun k l hkl => by
    have h := hr f (k - r f)
    have h' := hr f (l - r f)
    rw [sub_add_cancel] at h h'
    exact sub_left_injective (hT f (σ.injective (h.symm.trans (hkl.trans h'))))
  have hemb : IsEmbedding fun x => g (T.faceMap f x) :=
    g.isEmbedding.comp (IsClosedEmbedding.of_continuous_injective_isClosedMap
      (T.continuous_faceMap f) ((T.faceMap_injective_iff f).2 (hT f))
      (T.isClosedMap_faceMap f)).isEmbedding
  have hemb' : IsEmbedding (T'.faceMap (τ f)) :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap
      (T'.continuous_faceMap _) ((T'.faceMap_injective_iff _).2 hT')
      (T'.isClosedMap_faceMap _)).isEmbedding
  have hrange : range (fun x => g (T.faceMap f x)) = range (T'.faceMap (τ f)) := by
    rw [← Surface.IdealTriangulation.faceSet, ← hface]
    exact range_comp g (T.faceMap f)
  let ψ : idealTriangle ≃ₜ idealTriangle :=
    hemb.toHomeomorph.trans ((Homeomorph.setCongr hrange).trans hemb'.toHomeomorph.symm)
  have hψ : ∀ x, g (T.faceMap f x) = T'.faceMap (τ f) (ψ x) := fun x =>
    (congrArg Subtype.val (hemb'.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hrange (hemb.toHomeomorph x)))).symm
  refine ⟨ψ, hψ, fun j x hx => ?_⟩
  have hj : j + 1 + 2 = j := by
    have : ∀ j : Fin 3, j + 1 + 2 = j := by decide
    exact this j
  have h1 : T'.faceMap (τ f) (ψ x) ∈ T'.edgeSet (T'.side (τ f) (j + 1 + r f)) := by
    rw [← hψ, hr, ← hedge]
    exact mem_image_of_mem g (T.faceMap_mem_edgeSet (by rw [hj]; exact hx))
  obtain ⟨l, hl, hx'⟩ := T'.faceMap_mem_edgeSet_iff.1 h1
  rw [hT' hl, add_right_comm, hj] at hx'
  exact hx'

end FaceIsotopic

/-- Two continuous logarithms of one function on the line differ by a constant. -/
private theorem sub_eq_sub_of_exp {a b : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ s, Complex.exp (a s) = Complex.exp (b s)) (s t : ℝ) : a s - a t = b s - b t := by
  have hc : Continuous fun s => b s + (a t - b t) := by fun_prop
  have hexp : Complex.exp (a t - b t) = 1 := by
    rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have key := Complex.isCoveringMap_exp.eq_of_comp_eq ha hc (funext fun s => Subtype.ext (by
    change Complex.exp (a s) = Complex.exp (b s + (a t - b t))
    rw [Complex.exp_add, hexp, mul_one, h])) t (by ring)
  rw [show a s = b s + (a t - b t) from congrFun key s]
  ring

/-- The change of the logarithm along a loop in the punctured plane is the same for freely
homotopic loops. -/
private theorem log_change_eq {K : ℝ × ℝ → ℂ} (hK : Continuous K) (h0 : ∀ q, K q ≠ 0)
    (hloop : ∀ t, K (t, 0) = K (t, 1)) {a b : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hKa : ∀ s, Complex.exp (a s) = K (0, s)) (hKb : ∀ s, Complex.exp (b s) = K (1, s)) :
    a 1 - a 0 = b 1 - b 0 := by
  obtain ⟨f, ⟨-, hf⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨K, hK⟩ : C(ℝ × ℝ, ℂ)) (a₀ := (0, 0)) (e₀ := Complex.log (K (0, 0)))
    (Complex.exp_log (h0 _)) fun q => h0 q
  have hf' : ∀ q, Complex.exp (f q) = K q := fun q => congrFun hf q
  have h1 := sub_eq_sub_of_exp (b := fun s => f (0, s)) ha (by fun_prop)
    (fun s => by rw [hKa, hf']) 1 0
  have h2 := sub_eq_sub_of_exp (b := fun s => f (1, s)) hb (by fun_prop)
    (fun s => by rw [hKb, hf']) 1 0
  have h3 := sub_eq_sub_of_exp (a := fun t => f (t, 1)) (b := fun t => f (t, 0)) (by fun_prop)
    (by fun_prop) (fun t => by rw [hf', hf', hloop]) 0 1
  linear_combination h1 - h2 + h3

open Surface.FoldedDisc (triangulation ang foldX foldY)

/-- The point of the plane under a point of the folded disc. -/
private noncomputable def inPlane (y : Surface.FoldedDisc.opens) : ℂ :=
  ⟨(y : Manifold.ClosedBall 2).val 0, (y : Manifold.ClosedBall 2).val 1⟩

/-- The logarithm of the point of the plane under a point of the folded triangle. -/
private noncomputable def logFold (x : idealTriangle) : ℂ :=
  (Real.log ((x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1) : ℂ) + (ang x : ℂ) * Complex.I

/-- The first two coordinates of a point of the ideal triangle do not vanish together. -/
private theorem radius_pos (x : idealTriangle) : 0 < (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 := by
  have hs := Surface.FoldedDisc.sum_three x.2.1
  have h2 := lt_of_le_of_ne (by linarith [x.2.1.1 0, x.2.1.1 1] : (x : Fin 3 → ℝ) 2 ≤ 1) (x.2.2 2)
  linarith

/-- The logarithm of a point of the folded triangle. -/
private theorem exp_logFold (x : idealTriangle) :
    Complex.exp (logFold x) = inPlane (triangulation.faceMap () x) := by
  have h : inPlane (triangulation.faceMap () x) = ⟨foldX x, foldY x⟩ := by
    unfold inPlane
    rw [Surface.FoldedDisc.faceMap_coe]
    rfl
  rw [h, logFold, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (radius_pos x),
    Complex.exp_mul_I]
  apply Complex.ext <;> simp [foldX, foldY, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The logarithm is continuous on the triangle. -/
private theorem continuous_logFold : Continuous logFold := by
  have hc : ∀ i, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have h := ((hc 0).add (hc 1))
  have h' : Continuous fun x : idealTriangle => ang x :=
    continuous_const.mul ((continuous_const.mul ((hc 1).div h fun x => (radius_pos x).ne')).sub
      continuous_const)
  exact (Complex.continuous_ofReal.comp (h.log fun x => (radius_pos x).ne')).add
    ((Complex.continuous_ofReal.comp h').mul continuous_const)


/-- A path across the folded triangle, from its side `2` to its side `1`, which becomes a loop in
the folded disc. -/
private noncomputable def across (s : ℝ) : idealTriangle :=
  ⟨![(1 - (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) / 2, (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) / 2,
    1 / 2], by
    have h := (projIcc (0 : ℝ) 1 zero_le_one s).2
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i
      · exact div_nonneg (sub_nonneg.2 h.2) two_pos.le
      · exact div_nonneg h.1 two_pos.le
      · exact one_half_pos.le
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · fin_cases i
      · change (1 - (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) / 2 ≠ 1
        linarith [h.1]
      · change (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) / 2 ≠ 1
        linarith [h.2]
      · change (1 / 2 : ℝ) ≠ 1
        norm_num⟩

/-- The path is continuous. -/
private theorem continuous_across : Continuous across := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h : Continuous fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  fin_cases i
  · exact (continuous_const.sub h).div_const 2
  · exact h.div_const 2
  · exact continuous_const

/-- The path starts in the middle of the side `2`. -/
private theorem across_zero : (across 0 : Fin 3 → ℝ) = ![1 / 2, 0, 1 / 2] := by
  simp [across]

/-- The path ends in the middle of the side `1`. -/
private theorem across_one : (across 1 : Fin 3 → ℝ) = ![0, 1 / 2, 1 / 2] := by
  simp [across]

/-- The change of angle along a path from the side `2` of the folded triangle to its side `1`. -/
private theorem im_logFold_sub {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) 1 = 0)
    (hy : (y : Fin 3 → ℝ) 0 = 0) : (logFold y - logFold x).im = 2 * Real.pi := by
  have h := radius_pos y
  rw [hy, zero_add] at h
  simp [logFold, Surface.FoldedDisc.ang_of_one_eq_zero hx,
    Surface.FoldedDisc.ang_of_zero_eq_zero hy h.ne']
  ring

/-- The folded disc is not isotopic side by side to its mirror image: an isotopy would interchange
the two sides of the radius, and reverse the loops around the centre. -/
private theorem not_isFaceIsotopic_folded (σ : Fin 2 ≃ Fin 2) (τ : Unit ≃ Unit) (r : Unit → Fin 3) :
    ¬ triangulation.IsFaceIsotopic triangulation.mirrored σ τ r := by
  rintro ⟨hside, g, hg, -, hface⟩
  obtain ⟨ψ, hψ, hψs⟩ := hface ()
  have hr : r () = 0 := by
    have h : ∀ r : Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) (-(1 + r)) = ![0, 1, 1] (-(2 + r)) →
        r = 0 := by decide
    exact h _ ((hside () 1).trans (hside () 2).symm)
  simp only [hr, add_zero] at hψs
  obtain ⟨G, h0, h1, -⟩ := Homeomorph.isotopic_iff.1 hg
  have hne : ∀ y, inPlane y ≠ 0 := fun y => by
    obtain ⟨⟨⟩, x, rfl⟩ := triangulation.exists_faceMap_eq y
    rw [← exp_logFold]
    exact Complex.exp_ne_zero _
  have hcont : Continuous inPlane := by
    have hc : ∀ i : Fin 2, Continuous fun y : Surface.FoldedDisc.opens =>
        (y : Manifold.ClosedBall 2).val i := fun i =>
      (EuclideanSpace.proj i).continuous.comp
        (Manifold.ClosedBall.continuous_val.comp continuous_subtype_val)
    exact Complex.equivRealProdCLM.symm.continuous.comp ((hc 0).prodMk (hc 1))
  have hglue : triangulation.faceMap () (across 0) = triangulation.faceMap () (across 1) := by
    refine triangulation.faceMap_eq_faceMap_iff.2 (Or.inr ⟨2, 1, by decide, rfl, ?_, ?_, ?_, ?_⟩)
    all_goals simp only [across_zero, across_one]; rfl
  have key := log_change_eq
    (K := fun q => inPlane (G (projIcc 0 1 zero_le_one q.1,
      triangulation.faceMap () (across q.2))))
    (hcont.comp (G.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      ((triangulation.continuous_faceMap ()).comp (continuous_across.comp continuous_snd)))))
    (fun q => hne _) (fun t => by simp only [hglue])
    (a := fun s => logFold (across s))
    (b := fun s => logFold (Surface.IdealTriangulation.mirror (ψ (across s))))
    (continuous_logFold.comp continuous_across)
    (continuous_logFold.comp (Surface.IdealTriangulation.mirror.continuous.comp
      (ψ.continuous.comp continuous_across)))
    (fun s => by
      rw [exp_logFold]
      simp [h0])
    (fun s => by
      rw [exp_logFold]
      have := hψ (across s)
      simp [h1, this])
  have ha := im_logFold_sub (x := across 0) (y := across 1) (by rw [across_zero]; rfl)
    (by rw [across_one]; rfl)
  have hb := im_logFold_sub (x := Surface.IdealTriangulation.mirror (ψ (across 1)))
    (y := Surface.IdealTriangulation.mirror (ψ (across 0)))
    (hψs 0 _ (by rw [across_one]; rfl)) (hψs 1 _ (by rw [across_zero]; rfl))
  rw [key] at ha
  have hπ := Real.pi_pos
  simp only [Complex.sub_im] at ha hb
  linarith

/-- The folded disc is isotopic with its face to its mirror image, but not side by side. -/
theorem isFaceIsotopic_folded :
    Published3.IdealTriangulation.IsFaceIsotopic triangulation triangulation.mirrored
        (Equiv.refl _) (Equiv.refl _) ∧
      ∀ σ τ r, ¬ triangulation.IsFaceIsotopic triangulation.mirrored σ τ r := by
  refine ⟨?_, not_isFaceIsotopic_folded⟩
  refine ⟨Homeomorph.refl _, Homeomorph.IsotopicB.refl _, fun e => ?_, fun f => ?_,
    fun f => ⟨0, ?_⟩⟩
  · rw [triangulation.mirrored_edgeSet]
    simp
  · have h : ∀ T : Surface.IdealTriangulation Surface.FoldedDisc.opens Unit (Fin 2),
        T.faceSet () = univ := fun T => eq_univ_of_forall fun s => by
      obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
      exact ⟨x, rfl⟩
    rw [h, h]
    simp
  · have h : ∀ k : Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) (-(k + 0)) = ![0, 1, 1] k := by decide
    exact h


section Chain

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- Isotopies side by side can be composed. -/
private theorem isFaceIsotopic_trans {T T' T'' : Surface.IdealTriangulation S F E}
    {σ σ' : E ≃ E} {τ τ' : F ≃ F} {r r' : F → Fin 3} (h : T.IsFaceIsotopic T' σ τ r)
    (h' : T'.IsFaceIsotopic T'' σ' τ' r') :
    T.IsFaceIsotopic T'' (σ.trans σ') (τ.trans τ') fun f => r f + r' (τ f) := by
  obtain ⟨hs, g, hg, he, hf⟩ := h
  obtain ⟨hs', g', hg', he', hf'⟩ := h'
  refine ⟨fun f k => ?_, g.trans g', hg.trans_homeomorph hg', fun e => ?_, fun f => ?_⟩
  · rw [Equiv.trans_apply, ← add_assoc, hs', hs]
    rfl
  · rw [Equiv.trans_apply, ← he', ← he, image_image]
    rfl
  · obtain ⟨ψ, hψ, hψs⟩ := hf f
    obtain ⟨ψ', hψ', hψs'⟩ := hf' (τ f)
    refine ⟨ψ.trans ψ', fun x => ?_, fun j x hx => ?_⟩
    · rw [Homeomorph.trans_apply, hψ, hψ']
      rfl
    · rw [← add_assoc]
      exact hψs' _ _ (hψs _ _ hx)

variable [DecidableEq F] {P : Set (Surface.IdealTriangulation S F E)}
  {T T' : Surface.IdealTriangulation S F E}

/-- A sequence of straight diagonal exchanges and isotopies side by side is a chain of moves with
faces. -/
theorem isFaceMoveChain_of_sides
    (h : Surface.IdealTriangulation.IsFaceMoveChain (fun T => T ∈ P) T T') :
    Published3.IdealTriangulation.IsFaceMoveChain P T T' := by
  induction h with
  | exchange T f₁ k₁ f₂ k₂ hf hd hT hT' =>
    exact ⟨hT, .single ⟨hT', Or.inl ⟨f₁, k₁, f₂, k₂, T.isDiagonalExchange_diagonalExchange hf hd⟩⟩⟩
  | reindex T T' σ τ r hT hT' h =>
    exact ⟨hT, .single ⟨hT', Or.inr ⟨σ, τ, isFaceIsotopic_of_sides h⟩⟩⟩
  | trans T T' T'' _ _ h h' => exact ⟨h.1, h.2.trans h'.2⟩

/-- A sequence of diagonal exchanges and of isotopies that keep the cyclic order of the sides is a
chain of moves. -/
theorem isMoveChain_of_sides
    (h : Surface.IdealTriangulation.IsMoveChain (fun T => T ∈ P) T T') :
    Published3.IdealTriangulation.IsMoveChain P T T' := by
  induction h with
  | exchange T T' f₁ k₁ f₂ k₂ hT hT' _ h =>
    exact ⟨hT, .single ⟨hT', Or.inl ⟨f₁, k₁, f₂, k₂, h⟩⟩⟩
  | reindex T T' σ τ r hT hT' h => exact ⟨hT, .single ⟨hT', Or.inr ⟨σ, h⟩⟩⟩
  | trans T T' T'' _ _ h h' => exact ⟨h.1, h.2.trans h'.2⟩

end Chain

/-- The folded disc and its mirror image are joined by a chain of moves with faces, but not by a
sequence of diagonal exchanges and of isotopies side by side, whatever triangulations it passes
through. -/
theorem isFaceMoveChain_folded :
    Published3.IdealTriangulation.IsFaceMoveChain univ triangulation triangulation.mirrored ∧
      ¬ Surface.IdealTriangulation.IsFaceMoveChain (fun T => T ∈ univ) triangulation
        triangulation.mirrored := by
  refine ⟨⟨mem_univ _, .single ⟨mem_univ _, Or.inr ⟨_, _, isFaceIsotopic_folded.1⟩⟩⟩, fun h => ?_⟩
  have key : ∀ {T T' : Surface.IdealTriangulation Surface.FoldedDisc.opens Unit (Fin 2)},
      Surface.IdealTriangulation.IsFaceMoveChain (fun T => T ∈ univ) T T' →
        ∃ σ τ r, T.IsFaceIsotopic T' σ τ r := by
    intro T T' h
    induction h with
    | exchange T f₁ k₁ f₂ k₂ hf => exact absurd rfl hf
    | reindex T T' σ τ r _ _ h => exact ⟨σ, τ, r, h⟩
    | trans T T' T'' _ _ h h' =>
      obtain ⟨σ, τ, r, h⟩ := h
      obtain ⟨σ', τ', r', h'⟩ := h'
      exact ⟨_, _, _, isFaceIsotopic_trans h h'⟩
  obtain ⟨σ, τ, r, h⟩ := key h
  exact not_isFaceIsotopic_folded σ τ r h

open Surface.IdealTriangulation (square) in
/-- The square cut by a diagonal and the same square with the sides of its faces read clockwise
are joined by a chain of moves through these two triangulations, but not by a sequence of diagonal
exchanges and of isotopies that keep the cyclic order of the sides. -/
theorem isMoveChain_square :
    Published3.IdealTriangulation.IsMoveChain {square, square.mirrored} square square.mirrored ∧
      ¬ Surface.IdealTriangulation.IsMoveChain
        (fun T => T ∈ ({square, square.mirrored} : Set _)) square square.mirrored := by
  refine ⟨⟨Or.inl rfl, .single ⟨Or.inr rfl, Or.inr ⟨Equiv.refl _, Homeomorph.refl _,
    Homeomorph.IsotopicB.refl _, fun e => by rw [square.mirrored_edgeSet]; simp⟩⟩⟩, fun h => ?_⟩
  have hedge : ∀ {T}, T ∈ ({square, square.mirrored} : Set _) →
      ∀ e, T.edgeSet e = square.edgeSet e := by
    rintro T (rfl | rfl) e
    · rfl
    · exact square.mirrored_edgeSet e
  have hside : ∀ (g : Fin 2) (r : Fin 3), ¬ ∀ k, Surface.IdealTriangulation.squareSide g
      (-(k + r)) = Surface.IdealTriangulation.squareSide 0 k := by decide
  have key : ∀ {T T'}, Surface.IdealTriangulation.IsMoveChain
      (fun T => T ∈ ({square, square.mirrored} : Set _)) T T' → T = square → T' = square := by
    intro T T' h
    induction h with
    | exchange T T' f₁ k₁ f₂ k₂ hT hT' hf h =>
      exact absurd ((hedge hT' _).trans (hedge hT _).symm)
        (Surface.IdealTriangulationMovesSanity.edgeSet_ne_of_isDiagonalExchange h hf)
    | reindex T T' σ τ r hT hT' h hs =>
      rintro rfl
      refine hT'.resolve_right ?_
      rintro rfl
      obtain rfl := SquareIsotopy.eq_refl_of_isIsotopic (fun e _ => hedge hT' e) h
      exact hside (τ 0) (r 0) (hs 0)
    | trans T T' T'' _ _ h h' => exact fun hT => h' (h hT)
  have h1 := key h rfl
  have h2 : ∀ k, square.mirrored.side 0 k = square.side 0 k := fun k => by rw [h1]
  exact hside 0 0 fun k => by
    rw [add_zero]
    exact h2 k

end Published3.Links.TriangulationChain
