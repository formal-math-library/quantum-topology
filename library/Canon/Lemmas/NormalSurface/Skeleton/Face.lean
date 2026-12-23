/-
A face of the tetrahedron and the normal arcs in it.
-/
import Canon.Lemmas.NormalSurface.GluingPieces
import Canon.Lemmas.Topology.ConvexCuts
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Normal arcs in a face

A face of the tetrahedron is a disc.  A corner arc in it is the image of a straight segment
which cuts off one corner under a homeomorphism of the face which keeps its sides; it is a
squeezable cut of the face.

## Main definitions

* `NormalSurface.faceSet`, `NormalSurface.faceBoundary`: a closed face and its boundary.
* `NormalSurface.IsFaceMap`: the homeomorphisms of a face which keep its sides.
* `NormalSurface.IsCornerArc`: the arcs which cut off one corner.

## Main results

* `NormalSurface.isBallPair_face`: the face is a disc.
* `NormalSurface.IsCornerArc.isGoodCut`: a corner arc is a squeezable cut.
-/

open Set Metric Topology

namespace NormalSurface

/-- The closed face opposite the corner `a`. -/
def faceSet (a : Fin 4) : Set (stdSimplex ℝ (Fin 4)) := {x | (x : Fin 4 → ℝ) a = 0}

/-- The three sides of the face. -/
def faceBoundary (a : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | (x : Fin 4 → ℝ) a = 0 ∧ ∃ i, i ≠ a ∧ (x : Fin 4 → ℝ) i = 0}

/-- A homeomorphism of a face which keeps its sides. -/
structure IsFaceMap (a : Fin 4) (ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) : Prop where
  /-- It is continuous on the face. -/
  continuousOn : ContinuousOn ψ (faceSet a)
  /-- It carries the face onto itself. -/
  bijOn : BijOn ψ (faceSet a) (faceSet a)
  /-- It keeps the vanishing coordinates. -/
  apply_eq_zero_iff : ∀ x ∈ faceSet a, ∀ i, (ψ x : Fin 4 → ℝ) i = 0 ↔ (x : Fin 4 → ℝ) i = 0

/-- An arc in the face opposite `a` which cuts off the corner `b`. -/
def IsCornerArc (a b : Fin 4) (A : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  b ≠ a ∧ ∃ (ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) (c : Fin 4 → ℝ),
    IsFaceMap a ψ ∧ c b < 0 ∧ (∀ i, i ≠ a → i ≠ b → 0 < c i) ∧
      A = ψ '' (faceSet a ∩ {x | affineValue c x = 0})

/-- A face-preserving map is a face map on each face. -/
theorem IsFacePreserving.isFaceMap {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (h : IsFacePreserving φ) (a : Fin 4) : IsFaceMap a φ where
  continuousOn := φ.continuous.continuousOn
  bijOn := ⟨fun x hx => (h x a).2 hx, φ.injective.injOn, fun y hy =>
    ⟨φ.symm y, (h _ a).1 (by rw [φ.apply_symm_apply]; exact hy), φ.apply_symm_apply y⟩⟩
  apply_eq_zero_iff x _ i := h x i

/-- A face map as a homeomorphism of the face. -/
theorem IsFaceMap.exists_homeomorph {a : Fin 4}
    {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (h : IsFaceMap a ψ) :
    ∃ e : faceSet a ≃ₜ faceSet a, (∀ x : faceSet a, (e x : stdSimplex ℝ (Fin 4)) = ψ x) ∧
      e '' (Subtype.val ⁻¹' faceBoundary a) = Subtype.val ⁻¹' faceBoundary a := by
  have hcl : IsClosed (faceSet a) :=
    isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const
  have : CompactSpace (faceSet a) := isCompact_iff_compactSpace.1 hcl.isCompact
  let f : faceSet a → faceSet a := h.bijOn.mapsTo.restrict ψ _ _
  have hf : Continuous f := h.continuousOn.mapsToRestrict h.bijOn.mapsTo
  have hb : Function.Bijective f := by
    refine ⟨fun x y e => Subtype.ext (h.bijOn.injOn x.2 y.2 (congrArg Subtype.val e)), fun y => ?_⟩
    obtain ⟨x, hx, e⟩ := h.bijOn.surjOn y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb), fun x => rfl, ?_⟩
  have hpre : f ⁻¹' (Subtype.val ⁻¹' faceBoundary a) = Subtype.val ⁻¹' faceBoundary a := by
    ext x
    exact and_congr (iff_of_true (f x).2 x.2)
      (exists_congr fun i => and_congr_right fun _ => h.apply_eq_zero_iff x x.2 i)
  show f '' _ = _
  conv_lhs => rw [← hpre]
  exact image_preimage_eq _ hb.2

/-- The face in the coordinates of two of its corners. -/
def faceBody : Set (Fin 2 → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

/-- The body is convex and compact, and its interior is cut out strictly. -/
theorem faceBody_properties : Convex ℝ faceBody ∧ IsCompact faceBody ∧
    interior faceBody = {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} ∧
    (interior faceBody).Nonempty := by
  have hsum : Continuous fun u : Fin 2 → ℝ => ∑ i, u i := by fun_prop
  have heq : faceBody = (⋂ i, (fun u : Fin 2 → ℝ => u i) ⁻¹' Ici 0) ∩
      (fun u => ∑ i, u i) ⁻¹' Iic 1 := by
    ext u
    simp [faceBody]
  have hint : interior faceBody = {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} := by
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
    have hL : ⇑L = fun u => ∑ i, u i := by ext u; simp [L]
    have hLs : Function.Surjective L := fun y => ⟨Pi.single 0 y, by simp [hL]⟩
    have h1 := (L.isOpenMap hLs).preimage_interior_eq_interior_preimage L.continuous (Iic (1 : ℝ))
    rw [interior_Iic, hL] at h1
    rw [heq, interior_inter, interior_iInter_of_finite, ← h1]
    simp only [← (isOpenMap_eval _).preimage_interior_eq_interior_preimage (continuous_apply _),
      interior_Ici]
    ext u
    simp
  refine ⟨?_, ?_, hint, hint ▸ ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩⟩
  · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ s t hs ht hst
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (hu i)) (mul_nonneg ht (hv i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith
  · exact (isCompact_univ_pi fun _ : Fin 2 =>
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      (heq ▸ (isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)).inter
        (isClosed_Iic.preimage hsum)) fun u hu i _ =>
      ⟨hu.1 i, (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2⟩

/-- The coordinates of a face. -/
theorem exists_faceBody_homeomorph (a : Fin 4) : ∃ e : faceBody ≃ₜ faceSet a,
    (∀ u : faceBody, (u : Fin 2 → ℝ) ∈ frontier faceBody ↔
      (e u : stdSimplex ℝ (Fin 4)) ∈ faceBoundary a) ∧
    ∀ c : Fin 4 → ℝ, ∃ f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ, ∀ u : faceBody, f u = affineValue c (e u) := by
  obtain ⟨-, hcomp, hint, -⟩ := faceBody_properties
  let w : (Fin 2 → ℝ) → Fin 3 → ℝ := fun u => Fin.snoc u (1 - ∑ i, u i)
  let v : (Fin 2 → ℝ) → Fin 4 → ℝ := fun u => Fin.insertNth a 0 (w u)
  have hw : ∀ u ∈ faceBody, ∀ j, 0 ≤ w u j := fun u hu j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [w, Fin.snoc_last]
      linarith [hu.2]
    · simp only [w, Fin.snoc_castSucc]
      exact hu.1 i
  have hwsum : ∀ u, ∑ j, w u j = 1 := fun u => by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  have hv : ∀ u ∈ faceBody, v u ∈ stdSimplex ℝ (Fin 4) := fun u hu => by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.succAboveCases a ?_ (fun j => ?_) i
      · simp [v]
      · simp only [v, Fin.insertNth_apply_succAbove]
        exact hw u hu j
    · show ∑ i, v u i = 1
      rw [Fin.sum_univ_succAbove _ a]
      simp [v, hwsum]
  let e : faceBody ≃ₜ faceSet a :=
    { toFun := fun u => ⟨⟨v u, hv u u.2⟩, show v u a = 0 by simp [v]⟩
      invFun := fun x => ⟨fun i => (x.1 : Fin 4 → ℝ) (a.succAbove i.castSucc),
        fun i => x.1.2.1 _, by
          have h : ∑ i, (x.1 : Fin 4 → ℝ) i = 1 := x.1.2.2
          rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_castSucc, show (x.1 : Fin 4 → ℝ) a = 0
            from x.2] at h
          show ∑ i : Fin 2, (x.1 : Fin 4 → ℝ) (a.succAbove i.castSucc) ≤ 1
          linarith [coord_nonneg x.1 (a.succAbove (Fin.last 2))]⟩
      left_inv := fun u => Subtype.ext <| funext fun i => by
        show v u (a.succAbove i.castSucc) = _
        simp [v, w]
      right_inv := fun x => Subtype.ext <| Subtype.ext <| funext fun i => by
        show v _ i = (x.1 : Fin 4 → ℝ) i
        have h : ∑ i, (x.1 : Fin 4 → ℝ) i = 1 := x.1.2.2
        rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_castSucc, show (x.1 : Fin 4 → ℝ) a = 0
          from x.2] at h
        refine Fin.succAboveCases a ?_ (fun j => ?_) i
        · simp only [v, Fin.insertNth_apply_same]
          exact x.2.symm
        · simp only [v, Fin.insertNth_apply_succAbove]
          refine Fin.lastCases ?_ (fun k => ?_) j
          · simp only [w, Fin.snoc_last]
            linarith
          · simp [w]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact Continuous.finInsertNth a continuous_const
          (Continuous.finSnoc (by fun_prop) (by fun_prop))
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun i => (continuous_apply (a.succAbove i.castSucc)).comp
          (continuous_subtype_val.comp continuous_subtype_val)) _ }
  refine ⟨e, fun u => ?_, fun c => ?_⟩
  · rw [hcomp.isClosed.frontier_eq, hint, mem_sdiff, mem_ofPred_eq]
    show _ ↔ (v u a = 0 ∧ ∃ i, i ≠ a ∧ v u i = 0)
    constructor
    · rintro ⟨-, h⟩
      refine ⟨by simp [v], ?_⟩
      by_contra hne
      push Not at hne
      refine h ⟨fun i => (u.2.1 i).lt_of_ne fun e0 => hne (a.succAbove i.castSucc)
        (Fin.succAbove_ne _ _) (by simp [v, w, ← e0]), u.2.2.lt_of_ne fun h1 => ?_⟩
      exact hne (a.succAbove (Fin.last 2)) (Fin.succAbove_ne _ _)
        (by simp only [v, w, Fin.insertNth_apply_succAbove, Fin.snoc_last, h1, sub_self])
    · rintro ⟨-, i, hi, h0⟩
      refine ⟨u.2, fun h => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp only [v, Fin.insertNth_apply_succAbove] at h0
      revert h0
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [w, Fin.snoc_last]
        intro h0
        linarith [h.2]
      · simp only [w, Fin.snoc_castSucc]
        exact (h.1 k).ne'
  · refine ⟨AffineMap.const ℝ _ (c (a.succAbove (Fin.last 2))) +
      (∑ i : Fin 2, (c (a.succAbove i.castSucc) - c (a.succAbove (Fin.last 2))) •
        LinearMap.proj i).toAffineMap, fun u => ?_⟩
    show _ = ∑ i, c i * v u i
    rw [Fin.sum_univ_succAbove _ a]
    simp [v, w, Fin.sum_univ_castSucc (n := 2), Fin.sum_univ_two]
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
    ring

/-- The face is a disc. -/
theorem isBallPair_face (a : Fin 4) :
    BallCut.IsBallPair ℂ (univ : Set (faceSet a)) (Subtype.val ⁻¹' faceBoundary a) := by
  obtain ⟨hconv, hcomp, -, hne⟩ := faceBody_properties
  obtain ⟨e, he, -⟩ := exists_faceBody_homeomorph a
  have h := (BallCut.isBallPair_convex (E := ℂ) (by simp [Complex.finrank_real_complex]) hconv
    hcomp hne subset_rfl (T := frontier faceBody) fun x _ => Iff.rfl).image e
  rwa [show e '' (Subtype.val ⁻¹' faceBody) = univ by simp [Subtype.coe_preimage_self],
    show e '' (Subtype.val ⁻¹' frontier faceBody) = Subtype.val ⁻¹' faceBoundary a by
      rw [show (Subtype.val ⁻¹' frontier faceBody : Set faceBody) =
        e ⁻¹' (Subtype.val ⁻¹' faceBoundary a) from Set.ext he,
        image_preimage_eq _ e.surjective]] at h

/-- The corners of a face. -/
theorem cornerPoint_mem_faceSet {a b : Fin 4} (h : b ≠ a) : cornerPoint b ∈ faceSet a := by
  show (cornerPoint b : Fin 4 → ℝ) a = 0
  simp [cornerPoint_apply, Pi.single_eq_of_ne h.symm]

/-- A corner arc lies in its face. -/
theorem IsCornerArc.subset_faceSet {a b : Fin 4} {A : Set (stdSimplex ℝ (Fin 4))}
    (h : IsCornerArc a b A) : A ⊆ faceSet a := by
  obtain ⟨-, ψ, c, hψ, -, -, rfl⟩ := h
  rintro _ ⟨x, hx, rfl⟩
  exact hψ.bijOn.mapsTo hx.1

/-- **A corner arc is a squeezable cut of its face.** -/
theorem IsCornerArc.isGoodCut {a b : Fin 4} {A : Set (stdSimplex ℝ (Fin 4))}
    (h : IsCornerArc a b A) :
    BallCut.IsGoodCut ℂ ℝ (Subtype.val ⁻¹' faceBoundary a)
      (Subtype.val ⁻¹' A : Set (faceSet a)) := by
  obtain ⟨hba, ψ, c, hψ, hcb, hci, rfl⟩ := h
  obtain ⟨hconv, hcomp, -, hne⟩ := faceBody_properties
  obtain ⟨e, he, hec⟩ := exists_faceBody_homeomorph a
  obtain ⟨f, hf⟩ := hec c
  obtain ⟨k, hka, hkb⟩ :=
    (by decide : ∀ a b : Fin 4, ∃ k, k ≠ a ∧ k ≠ b) a b
  have hval : ∀ j, (hj : j ≠ a) → f (e.symm ⟨_, cornerPoint_mem_faceSet hj⟩) = c j := fun j hj => by
    rw [hf, e.apply_symm_apply, affineValue_cornerPoint]
  have hgood := BallCut.isGoodCut_hyperplane (E := ℂ) (F := ℝ) (f := f) (K := faceBody)
    (by simp [Complex.finrank_real_complex]) (by simp) hconv hcomp hne
    ⟨_, (e.symm _).2, (hval b hba).trans_lt hcb⟩
    ⟨_, (e.symm _).2, (hci k hka hkb).trans_eq (hval k hka).symm⟩
  have h1 := hgood.image e (S' := Subtype.val ⁻¹' faceBoundary a) (by
    rw [show (Subtype.val ⁻¹' frontier faceBody : Set faceBody) =
      e ⁻¹' (Subtype.val ⁻¹' faceBoundary a) from Set.ext he, image_preimage_eq _ e.surjective])
  rw [show {x : faceBody | f x = 0} = e ⁻¹' {y : faceSet a | affineValue c y.1 = 0} from
    Set.ext fun u => by simp [hf], image_preimage_eq _ e.surjective] at h1
  obtain ⟨E, hE, hEb⟩ := hψ.exists_homeomorph
  have h2 := h1.image E hEb
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, hxy⟩
    exact ⟨⟨x, hx⟩, hx0, Subtype.ext ((hE _).trans hxy)⟩
  · rintro ⟨x, hx0, rfl⟩
    exact ⟨x, ⟨x.2, hx0⟩, (hE x).symm⟩

end NormalSurface
