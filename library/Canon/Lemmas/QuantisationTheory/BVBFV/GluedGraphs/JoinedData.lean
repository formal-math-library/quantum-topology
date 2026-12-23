/-
The forms of the Feynman rules of a glued manifold made from those of the pieces.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GluedPieces
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibre

/-!
# The forms of a glued manifold made from those of the pieces

Pairing the states of two pieces along the seam joins the graphs of the pieces.  Two propagators
ending at one seam point become one propagator from the second piece to the first, a propagator
and a representative ending at one seam point become a representative on the other piece.  The
residual coordinates are those of both pieces.  These forms are determined only off the seam.

## Main definitions

* `QuantisationTheory.BVBFV.crossEdges`, `crossLeafA`, `crossLeafB`: the pairs of forms at a seam
  point.
* `QuantisationTheory.BVBFV.joinedData`: gauge data of the glued manifold on both residual spaces.
* `QuantisationTheory.BVBFV.IsJoinedForms`: the forms are those made from the pieces.

## Main results

* `QuantisationTheory.BVBFV.exists_isJoinedForms`: such forms exist.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The model vectors at points of a manifold of dimension `n + 1`. -/
abbrev PointVector (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (n + 1))

/-- The model vectors at points of a seam. -/
abbrev SeamVector (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- A seam point in the first piece. -/
def seamPointFst (s : G.S) : P₁.M :=
  P₁.incl (G.seam₁ s)

/-- A seam point in the second piece. -/
def seamPointSnd (s : G.S) : P₂.M :=
  P₂.incl (G.seam₂ s)

/-- The differential of the seam in the first piece. -/
def seamTangentFst (s : G.S) : SeamVector n →L[ℝ] PointVector n :=
  mfderiv (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) s

/-- The differential of the seam in the second piece. -/
def seamTangentSnd (s : G.S) : SeamVector n →L[ℝ] PointVector n :=
  mfderiv (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) s

/-- The differential of the folding map on the first piece. -/
def foldTangentFst (x : P₁.M) :
    PointVector n →L[ℝ] PointVector n :=
  mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) x

/-- The differential of the folding map on the second piece. -/
def foldTangentSnd (x : P₂.M) :
    PointVector n →L[ℝ] PointVector n :=
  mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) x

/-- The propagator of a manifold at a pair of points, on the images of vectors. -/
def propagatorAt {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : (p : M × M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (p : M × M) (A B : E →L[ℝ] PointVector n) : HomForm E :=
  ⟨n, (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ
      from η p).compContinuousLinearMap (A.prod B)⟩

/-- A form of a manifold at a point, on the images of vectors. -/
def representativeAt {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (χ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (x : M)
    (A : E →L[ℝ] PointVector n) : HomForm E :=
  ⟨q, (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from χ x).compContinuousLinearMap A⟩

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)


/-- The propagators from a point of the second piece to a seam point and from there to a point of
the first piece. -/
def crossEdges (x : P₂.M) (y : P₁.M) (s : G.S) :
    List (HomForm ((PointVector n × PointVector n) × SeamVector n)) :=
  let outer := ContinuousLinearMap.fst ℝ (PointVector n × PointVector n) (SeamVector n)
  let inner := ContinuousLinearMap.snd ℝ (PointVector n × PointVector n) (SeamVector n)
  [propagatorAt c₂.gaugeData.eta (x, seamPointSnd G s)
      ((ContinuousLinearMap.fst ℝ (PointVector n) (PointVector n)).comp outer)
      ((seamTangentSnd G s).comp inner),
    propagatorAt c₁.gaugeData.eta (seamPointFst G s, y) ((seamTangentFst G s).comp inner)
      ((ContinuousLinearMap.snd ℝ (PointVector n) (PointVector n)).comp outer)]

/-- The propagator from a point of the second piece to a seam point and a representative of the
first piece there. -/
def crossLeafA (r : c₁.gaugeData.Res) (x : P₂.M) (s : G.S) :
    List (HomForm (PointVector n × SeamVector n)) :=
  let inner := ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)
  [propagatorAt c₂.gaugeData.eta (x, seamPointSnd G s)
      (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n))
      ((seamTangentSnd G s).comp inner),
    representativeAt (c₁.gaugeData.chi r) (seamPointFst G s) ((seamTangentFst G s).comp inner)]

/-- A representative of the second piece at a seam point and the propagator from there to a point
of the first piece. -/
def crossLeafB (r : c₂.gaugeData.Res) (y : P₁.M) (s : G.S) :
    List (HomForm (PointVector n × SeamVector n)) :=
  let inner := ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)
  [representativeAt (c₂.gaugeData.chiDual r) (seamPointSnd G s) ((seamTangentSnd G s).comp inner),
    propagatorAt c₁.gaugeData.eta (seamPointFst G s, y) ((seamTangentFst G s).comp inner)
      (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n))]

/-- The degrees of the residual coordinates of both pieces. -/
abbrev joinedDegree : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℕ :=
  Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg

/-- **Gauge data of the glued manifold on the residual coordinates of both pieces**, given its
forms. -/
def joinedData (_G : BoundaryGluing P₁ P₂ P)
    (chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ)
    (chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ)
    (eta : (p : P.M × P.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ) :
    GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := c₁.gaugeData.Res ⊕ c₂.gaugeData.Res
  deg := joinedDegree c₁ c₂
  chi := chi
  chiDual := chiDual
  eta := eta

/-- **The forms are those made from the pieces**, at points off the seam: on one piece the forms of
that piece; from the second piece to the first the fibre integral of two propagators, in the other
direction zero; a representative goes on to the other piece by the propagator, to the second from
an `A`-field of the first and to the first from a `B`-field of the second. -/
structure IsJoinedForms
    (chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ)
    (chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ)
    (eta : (p : P.M × P.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ) : Prop where
  /-- The propagator on the first piece. -/
  eta_fst : ∀ x x', x ∉ range (seamPointFst G) → x' ∉ range (seamPointFst G) →
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        eta (G.fold (Sum.inl x), G.fold (Sum.inl x'))).compContinuousLinearMap
        ((foldTangentFst G x).prodMap (foldTangentFst G x')) =
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from c₁.gaugeData.eta (x, x'))
  /-- The propagator on the second piece. -/
  eta_snd : ∀ x x', x ∉ range (seamPointSnd G) → x' ∉ range (seamPointSnd G) →
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        eta (G.fold (Sum.inr x), G.fold (Sum.inr x'))).compContinuousLinearMap
        ((foldTangentSnd G x).prodMap (foldTangentSnd G x')) =
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from c₂.gaugeData.eta (x, x'))
  /-- The propagator from the second piece to the first. -/
  eta_cross : ∀ x y, x ∉ range (seamPointSnd G) → y ∉ range (seamPointFst G) →
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        eta (G.fold (Sum.inr x), G.fold (Sum.inl y))).compContinuousLinearMap
        ((foldTangentSnd G x).prodMap (foldTangentFst G y)) =
    seamFibre G.seamOrientation n (crossEdges G c₁ c₂ x y)
  /-- There is none from the first piece to the second. -/
  eta_opposite : ∀ x y, x ∉ range (seamPointFst G) → y ∉ range (seamPointSnd G) →
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        eta (G.fold (Sum.inl x), G.fold (Sum.inr y))) = 0
  /-- An `A`-representative of the first piece there. -/
  chi_fst : ∀ r x, x ∉ range (seamPointFst G) →
    (show PointVector n [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ from
        chi (Sum.inl r) (G.fold (Sum.inl x))).compContinuousLinearMap
        (foldTangentFst G x) =
    (show PointVector n [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ from c₁.gaugeData.chi r x)
  /-- An `A`-representative of the first piece on the second. -/
  chi_cross : ∀ r x, x ∉ range (seamPointSnd G) →
    (show PointVector n [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ from
        chi (Sum.inl r) (G.fold (Sum.inr x))).compContinuousLinearMap
        (foldTangentSnd G x) =
    ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg r + 1))) •
      seamFibre G.seamOrientation (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x)
  /-- An `A`-representative of the second piece there. -/
  chi_snd : ∀ r x, x ∉ range (seamPointSnd G) →
    (show PointVector n [⋀^Fin (c₂.gaugeData.deg r)]→L[ℝ] ℝ from
        chi (Sum.inr r) (G.fold (Sum.inr x))).compContinuousLinearMap
        (foldTangentSnd G x) =
    (show PointVector n [⋀^Fin (c₂.gaugeData.deg r)]→L[ℝ] ℝ from c₂.gaugeData.chi r x)
  /-- An `A`-representative of the second piece is zero on the first. -/
  chi_opposite : ∀ r x, x ∉ range (seamPointFst G) →
    (show PointVector n [⋀^Fin (c₂.gaugeData.deg r)]→L[ℝ] ℝ from
        chi (Sum.inr r) (G.fold (Sum.inl x))) = 0
  /-- A `B`-representative of the first piece there. -/
  chiDual_fst : ∀ r x, x ∉ range (seamPointFst G) →
    (show PointVector n [⋀^Fin (n + 1 - c₁.gaugeData.deg r)]→L[ℝ] ℝ from
        chiDual (Sum.inl r) (G.fold (Sum.inl x))).compContinuousLinearMap
        (foldTangentFst G x) =
    (show PointVector n [⋀^Fin (n + 1 - c₁.gaugeData.deg r)]→L[ℝ] ℝ from c₁.gaugeData.chiDual r x)
  /-- A `B`-representative of the first piece is zero on the second. -/
  chiDual_opposite : ∀ r x, x ∉ range (seamPointSnd G) →
    (show PointVector n [⋀^Fin (n + 1 - c₁.gaugeData.deg r)]→L[ℝ] ℝ from
        chiDual (Sum.inl r) (G.fold (Sum.inr x))) = 0
  /-- A `B`-representative of the second piece there. -/
  chiDual_snd : ∀ r x, x ∉ range (seamPointSnd G) →
    (show PointVector n [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ from
        chiDual (Sum.inr r) (G.fold (Sum.inr x))).compContinuousLinearMap
        (foldTangentSnd G x) =
    (show PointVector n [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ from c₂.gaugeData.chiDual r x)
  /-- A `B`-representative of the second piece on the first. -/
  chiDual_cross : ∀ r y, y ∉ range (seamPointFst G) →
    (show PointVector n [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ from
        chiDual (Sum.inr r) (G.fold (Sum.inl y))).compContinuousLinearMap
        (foldTangentFst G y) =
    seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r y)

/-- Off the seam a point of the first piece does not lie over it. -/
theorem inl_notMem_preimage_seam {x : P₁.M} (hx : x ∉ range (seamPointFst G)) :
    (Sum.inl x : P₁.M ⊕ P₂.M) ∈ (G.fold ⁻¹' range G.seam)ᶜ := fun h => by
  rcases G.isCutAlong.2.2.2.2.2.2.1.2.2.1.subset h with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hx ⟨s, Sum.inl_injective hs⟩
  · exact Sum.inr_ne_inl hs

/-- Off the seam a point of the second piece does not lie over it. -/
theorem inr_notMem_preimage_seam {x : P₂.M} (hx : x ∉ range (seamPointSnd G)) :
    (Sum.inr x : P₁.M ⊕ P₂.M) ∈ (G.fold ⁻¹' range G.seam)ᶜ := fun h => by
  rcases G.isCutAlong.2.2.2.2.2.2.1.2.2.1.subset h with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact Sum.inl_ne_inr hs
  · exact hx ⟨s, Sum.inr_injective hs⟩

/-- The folding map is injective off the seam. -/
theorem injOn_fold_offSeam : InjOn G.fold (G.fold ⁻¹' range G.seam)ᶜ :=
  G.isCutAlong.2.2.2.2.2.2.1.2.2.2

/-- The folding map has bijective differentials on the first piece. -/
theorem bijective_foldTangentFst (x : P₁.M) : Function.Bijective (foldTangentFst G x) :=
  (frameSign_mfderiv_of_preservesAt
    ((Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ x).2
      (G.preserves_fold (Sum.inl x)))).1

/-- The folding map has bijective differentials on the second piece. -/
theorem bijective_foldTangentSnd (x : P₂.M) : Function.Bijective (foldTangentSnd G x) :=
  (frameSign_mfderiv_of_preservesAt
    ((Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ x).2
      (G.preserves_fold (Sum.inr x)))).1

/-- A form read through the inverse of a bijective map pulls back to itself. -/
theorem compContinuousLinearMap_inverse_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] {q : ℕ}
    (a : E [⋀^Fin q]→L[ℝ] ℝ) (A : E →L[ℝ] F) (hA : Function.Bijective A) :
    (a.compContinuousLinearMap A.inverse).compContinuousLinearMap A = a := by
  obtain ⟨e, rfl⟩ : ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = A := by
    let l := LinearEquiv.ofBijective A.toLinearMap hA
    have : FiniteDimensional ℝ F := l.finiteDimensional
    exact ⟨l.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact ContinuousAlternatingMap.ext fun v =>
    congrArg a (funext fun i => e.symm_apply_apply (v i))

open Classical in
/-- A value given on each piece off the seam, at a point of the glued manifold. -/
def joinedValue {α : Type*} [Zero α] (f₁ : P₁.M → α) (f₂ : P₂.M → α) (z : P.M) : α :=
  if h : ∃ x, x ∉ range (seamPointFst G) ∧ G.fold (Sum.inl x) = z then f₁ h.choose
  else if h : ∃ x, x ∉ range (seamPointSnd G) ∧ G.fold (Sum.inr x) = z then f₂ h.choose
  else 0

/-- The value at a point of the first piece. -/
theorem joinedValue_inl {α : Type*} [Zero α] (f₁ : P₁.M → α) (f₂ : P₂.M → α) {x : P₁.M}
    (hx : x ∉ range (seamPointFst G)) : joinedValue G f₁ f₂ (G.fold (Sum.inl x)) = f₁ x := by
  have h : ∃ x', x' ∉ range (seamPointFst G) ∧ G.fold (Sum.inl x') = G.fold (Sum.inl x) :=
    ⟨x, hx, rfl⟩
  rw [joinedValue, dif_pos h]
  exact congrArg f₁ (Sum.inl_injective (injOn_fold_offSeam G
    (inl_notMem_preimage_seam G h.choose_spec.1) (inl_notMem_preimage_seam G hx) h.choose_spec.2))

/-- The value at a point of the second piece. -/
theorem joinedValue_inr {α : Type*} [Zero α] (f₁ : P₁.M → α) (f₂ : P₂.M → α) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd G)) : joinedValue G f₁ f₂ (G.fold (Sum.inr x)) = f₂ x := by
  have h₁ : ¬∃ x', x' ∉ range (seamPointFst G) ∧ G.fold (Sum.inl x') = G.fold (Sum.inr x) :=
    fun ⟨x', hx', he⟩ => Sum.inl_ne_inr (injOn_fold_offSeam G
      (inl_notMem_preimage_seam G hx') (inr_notMem_preimage_seam G hx) he)
  have h : ∃ x', x' ∉ range (seamPointSnd G) ∧ G.fold (Sum.inr x') = G.fold (Sum.inr x) :=
    ⟨x, hx, rfl⟩
  rw [joinedValue, dif_neg h₁, dif_pos h]
  exact congrArg f₂ (Sum.inr_injective (injOn_fold_offSeam G
    (inr_notMem_preimage_seam G h.choose_spec.1) (inr_notMem_preimage_seam G hx) h.choose_spec.2))

/-- **Forms made from the pieces exist.** -/
theorem exists_isJoinedForms : ∃ chi chiDual eta, IsJoinedForms G c₁ c₂ chi chiDual eta := by
  let i₁ := fun x => (foldTangentFst G x).inverse
  let i₂ := fun x => (foldTangentSnd G x).inverse
  have b₁ := bijective_foldTangentFst G
  have b₂ := bijective_foldTangentSnd G
  refine ⟨
    Sum.rec
      (fun r => joinedValue G
        (fun x => ContinuousAlternatingMap.compContinuousLinearMap
          (show PointVector n [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ from c₁.gaugeData.chi r x) (i₁ x))
        fun x => ContinuousAlternatingMap.compContinuousLinearMap
          (((-1 : ℝ) ^ (n * (c₁.gaugeData.deg r + 1))) •
            seamFibre G.seamOrientation (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x)) (i₂ x))
      (fun r => joinedValue G (fun _ => 0) fun x => ContinuousAlternatingMap.compContinuousLinearMap
        (show PointVector n [⋀^Fin (c₂.gaugeData.deg r)]→L[ℝ] ℝ from c₂.gaugeData.chi r x) (i₂ x)),
    Sum.rec
      (fun r => joinedValue G
        (fun x => ContinuousAlternatingMap.compContinuousLinearMap
          (show PointVector n [⋀^Fin (n + 1 - c₁.gaugeData.deg r)]→L[ℝ] ℝ from
              c₁.gaugeData.chiDual r x) (i₁ x))
        fun _ => 0)
      (fun r => joinedValue G
        (fun x => ContinuousAlternatingMap.compContinuousLinearMap
          (seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r x))
            (i₁ x))
        fun x => ContinuousAlternatingMap.compContinuousLinearMap
          (show PointVector n [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ from
              c₂.gaugeData.chiDual r x)
          (i₂ x)),
    fun p => joinedValue G
      (fun x => joinedValue G
        (fun x' => ContinuousAlternatingMap.compContinuousLinearMap
          (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from c₁.gaugeData.eta (x, x'))
          ((i₁ x).prodMap (i₁ x')))
        (fun _ => 0) p.2)
      (fun x => joinedValue G
        (fun y => ContinuousAlternatingMap.compContinuousLinearMap
          (seamFibre G.seamOrientation n (crossEdges G c₁ c₂ x y)) ((i₂ x).prodMap (i₁ y)))
        (fun x' => ContinuousAlternatingMap.compContinuousLinearMap
          (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from c₂.gaugeData.eta (x, x'))
          ((i₂ x).prodMap (i₂ x'))) p.2) p.1, ?_⟩
  have two : ∀ {a b : PointVector n →L[ℝ] PointVector n} (_ : Function.Bijective a)
      (_ : Function.Bijective b)
      (w : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ),
      (w.compContinuousLinearMap (a.inverse.prodMap b.inverse)).compContinuousLinearMap
        (a.prodMap b) = w := by
    intro a b ha hb w
    refine ContinuousAlternatingMap.ext fun v => congrArg w (funext fun i => Prod.ext ?_ ?_)
    · obtain ⟨e, rfl⟩ : ∃ e : PointVector n ≃L[ℝ] PointVector n,
        (e : PointVector n →L[ℝ] PointVector n) = a :=
        ⟨(LinearEquiv.ofBijective a.toLinearMap ha).toContinuousLinearEquiv, rfl⟩
      simp [ContinuousLinearMap.inverse_equiv]
    · obtain ⟨e, rfl⟩ : ∃ e : PointVector n ≃L[ℝ] PointVector n,
        (e : PointVector n →L[ℝ] PointVector n) = b :=
        ⟨(LinearEquiv.ofBijective b.toLinearMap hb).toContinuousLinearEquiv, rfl⟩
      simp [ContinuousLinearMap.inverse_equiv]
  refine ⟨fun x x' hx hx' => ?_, fun x x' hx hx' => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_,
    fun r x hx => ?_, fun r x hx => ?_, fun r x hx => ?_, fun r x hx => ?_, fun r x hx => ?_,
    fun r x hx => ?_, fun r x hx => ?_, fun r x hx => ?_⟩
  · dsimp only
    rw [joinedValue_inl G _ _ hx, joinedValue_inl G _ _ hx']
    exact two (b₁ x) (b₁ x') _
  · dsimp only
    rw [joinedValue_inr G _ _ hx, joinedValue_inr G _ _ hx']
    exact two (b₂ x) (b₂ x') _
  · dsimp only
    rw [joinedValue_inr G _ _ hx, joinedValue_inl G _ _ hy]
    exact two (b₂ x) (b₁ y) _
  · dsimp only
    rw [joinedValue_inl G _ _ hx, joinedValue_inr G _ _ hy]
    rfl
  · dsimp only
    rw [joinedValue_inl G _ _ hx]
    exact compContinuousLinearMap_inverse_comp _ _ (b₁ x)
  · dsimp only
    rw [joinedValue_inr G _ _ hx]
    exact compContinuousLinearMap_inverse_comp _ _ (b₂ x)
  · dsimp only
    rw [joinedValue_inr G _ _ hx]
    exact compContinuousLinearMap_inverse_comp _ _ (b₂ x)
  · dsimp only
    rw [joinedValue_inl G _ _ hx]
  · dsimp only
    rw [joinedValue_inl G _ _ hx]
    exact compContinuousLinearMap_inverse_comp _ _ (b₁ x)
  · dsimp only
    rw [joinedValue_inr G _ _ hx]
  · dsimp only
    rw [joinedValue_inr G _ _ hx]
    exact compContinuousLinearMap_inverse_comp _ _ (b₂ x)
  · dsimp only
    rw [joinedValue_inl G _ _ hx]
    exact compContinuousLinearMap_inverse_comp _ _ (b₁ x)

end QuantisationTheory.BVBFV
