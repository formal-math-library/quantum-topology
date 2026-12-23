import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendMap
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Restrict

/-!
# Images of compact pieces of families of bordisms

A compact piece of a family, over a closed set of times in the box, is carried by a fibrewise
diffeomorphism and cut to a grid. When the points landing in the box of the grid come from the
interior of the piece and the tangent spaces still surject onto the times, this is a family of
bordisms.

## Main definitions

* `Canon.Bordism.compactImage`: the moved and cut piece.

## Main results

* `Canon.Bordism.isBordismFamily_compactImage`
* `Canon.Bordism.map_fibreDeriv_le_compactImage`
-/

open CategoryTheory Set Filter
open scoped Topology ContDiff

namespace Canon.Bordism

variable {n N l l' : ℕ} {k k' : Fin n → ℕ} {I : IntervalGrid k l} {J : IntervalGrid k' l'}
  {M : Set (Point n l)} {α : C(TopologicalSimplex l', TopologicalSimplex l)}
  {C : Set (Fin n → ℝ)}
  {Θ : OpenPartialHomeomorph (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l')
    (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l')}

/-- The points of a family, in `N` height coordinates and pulled back along `α`, with times
in `C`. -/
def compactPiece (N : ℕ) (M : Set (Point n l))
    (α : C(TopologicalSimplex l', TopologicalSimplex l)) (C : Set (Fin n → ℝ)) :
    Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l') :=
  {q | inclPoint N (q.1, α q.2) ∈ M ∧ q.1.2 ∈ C}

/-- The image of a piece of a family, cut to the box of a grid. -/
def compactImage (J : IntervalGrid k' l')
    (Θ : OpenPartialHomeomorph (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l')
      (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l'))
    (M : Set (Point n l)) (α : C(TopologicalSimplex l', TopologicalSimplex l))
    (C : Set (Fin n → ℝ)) : Set (Point n l') :=
  {p | timeParam p ∈ J.box} ∩ inclPoint N '' (Θ '' compactPiece N M α C)

theorem mem_preimage_compactImage {q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l'} :
    q ∈ inclPoint N ⁻¹' compactImage J Θ M α C ↔
      (q.1.2, q.2) ∈ J.box ∧ q ∈ Θ '' compactPiece N M α C := by
  show (timeParam (inclPoint N q) ∈ J.box ∧ inclPoint N q ∈ inclPoint N '' _) ↔ _
  rw [inclPoint_injective.mem_set_image]
  rfl

theorem isCompact_compactPiece (hM : IsBordismFamily I M)
    (hC : IsCompact C) (hCI : ∀ t ∈ C, ∀ s, (t, s) ∈ I.box) :
    IsCompact (compactPiece N M α C) := by
  have hK := hM.proper (C ×ˢ univ) (hC.prod isCompact_univ) fun q hq ↦ hCI q.1 hq.1 q.2
  have hproj : Continuous fun p : Point n l ↦ projLinear n N p.1 :=
    (projLinear n N).continuous.comp continuous_fst
  have hincl : Continuous fun q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l' ↦
      inclPoint N (q.1, α q.2) :=
    (continuous_inclPoint N).comp (continuous_fst.prodMk (α.continuous.comp continuous_snd))
  have heq : compactPiece N M α C =
      (fun q ↦ inclPoint N (q.1, α q.2)) ⁻¹' (M ∩ timeParam ⁻¹' (C ×ˢ univ)) := by
    ext q
    simp [compactPiece, timeParam, inclPoint]
  rw [heq]
  refine ((hK.image hproj).prod isCompact_univ).of_isClosed_subset
    (hK.isClosed.preimage hincl) fun q hq ↦ ⟨⟨_, hq, ?_⟩, trivial⟩
  show projLinear n N (inclPoint N (q.1, α q.2)).1 = q.1
  rw [inclPoint_eq, projLinear_inclLinear]

/-- The derivative of the move maps the tangent spaces at the interior of the piece into those
of the image. -/
theorem map_fibreDeriv_le_compactImage (hsrc : compactPiece N M α C ⊆ Θ.source)
    (hsnd : ∀ q ∈ Θ.source, (Θ q).2 = q.2)
    (hs : IsSmoothAlongFibres (fun q ↦ (Θ q).1) Θ.source)
    {q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l'} (hq : q ∈ compactPiece N M α C)
    (hqC : q.1.2 ∈ interior C) (hqbox : ((Θ q).1.2, q.2) ∈ J.box) :
    Submodule.map (fibreDeriv (fun x ↦ (Θ x).1) q).toLinearMap
        (Submodule.span ℝ (tangentConeAt ℝ {e | inclPoint N (e, α q.2) ∈ M} q.1)) ≤
      Submodule.span ℝ (tangentConeAt ℝ
        {e | (e, (Θ q).2) ∈ inclPoint N ⁻¹' compactImage J Θ M α C} (Θ q).1) := by
  have hq2 : (Θ q).2 = q.2 := hsnd q (hsrc hq)
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  refine Submodule.subset_span ?_
  have hqs : q.1 ∈ {e | (e, q.2) ∈ Θ.source ∧ e.2 ∈ interior C ∧
      ((Θ (e, q.2)).1.2, q.2) ∈ J.box} :=
    ⟨hsrc hq, hqC, hqbox⟩
  have hopen : IsOpen {e | (e, q.2) ∈ Θ.source ∧ e.2 ∈ interior C ∧
      ((Θ (e, q.2)).1.2, q.2) ∈ J.box} := by
    have h₁ : IsOpen {e | (e, q.2) ∈ Θ.source} :=
      Θ.open_source.preimage (Continuous.prodMk_left q.2)
    have h₂ : ContinuousOn (fun e ↦ ((Θ (e, q.2)).1.2, q.2)) {e | (e, q.2) ∈ Θ.source} :=
      (((continuous_snd.comp continuous_fst).comp_continuousOn
        (Θ.continuousOn.comp (Continuous.prodMk_left q.2).continuousOn fun _ h ↦ h)).prodMk
          continuousOn_const)
    have h₃ := (h₂.isOpen_inter_preimage h₁ J.isOpen_box).inter
      ((isOpen_interior (s := C)).preimage (continuous_snd :
        Continuous (Prod.snd : (Fin N → ℝ) × (Fin n → ℝ) → Fin n → ℝ)))
    convert h₃ using 1
    ext e
    constructor
    · exact fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩
    · exact fun h ↦ ⟨h.1.1, h.2, h.1.2⟩
  rw [← tangentConeAt_inter_nhds (hopen.mem_nhds hqs)] at hu
  refine tangentConeAt_mono ?_
    ((hs.hasFDerivAt (hsrc hq)).hasFDerivWithinAt.mapsTo_tangent_cone hu)
  rintro _ ⟨e, ⟨he, hes, heC, heJ⟩, rfl⟩
  rw [hq2]
  show ((Θ (e, q.2)).1, q.2) ∈ inclPoint N ⁻¹' compactImage J Θ M α C
  rw [show ((Θ (e, q.2)).1, q.2) = Θ (e, q.2) from Prod.ext rfl (hsnd _ hes).symm]
  refine mem_preimage_compactImage.2 ⟨?_, (e, q.2), ⟨he, interior_subset heC⟩, rfl⟩
  rw [hsnd _ hes]
  exact heJ

/-- The image of a compact piece of a family, cut to a grid, is a family of bordisms when the
points over the box come from the interior of the piece and the derivative of the move still
surjects the tangent spaces onto the times. -/
theorem isBordismFamily_compactImage (hM : IsBordismFamily I M)
    (hfam : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' M))
    (hC : IsCompact C) (hCI : ∀ t ∈ C, ∀ s, (t, s) ∈ I.box)
    (hsrc : compactPiece N M α C ⊆ Θ.source)
    (hsnd : ∀ q ∈ Θ.source, (Θ q).2 = q.2)
    (hs : IsSmoothAlongFibres (fun q ↦ (Θ q).1) Θ.source)
    (hs' : IsSmoothAlongFibres (fun q ↦ (Θ.symm q).1) Θ.target)
    (hint : ∀ q ∈ compactPiece N M α C, ((Θ q).1.2, q.2) ∈ J.box → q.1.2 ∈ interior C)
    (hsub : ∀ q ∈ compactPiece N M α C, ((Θ q).1.2, q.2) ∈ J.box → ∀ j t,
      (Θ q).1.2 j ∈ Icc ((J j).lo t q.2) ((J j).hi t q.2) → ∀ w : Fin n → ℝ,
        ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | inclPoint N (e, α q.2) ∈ M} q.1),
          ∀ j', j ≤ j' → (fibreDeriv (fun x ↦ (Θ x).1) q v).2 j' = w j') :
    IsBordismFamily J (compactImage J Θ M α C) := by
  have hpiece : IsCompact (compactPiece N M α C) := isCompact_compactPiece hM hC hCI
  have hY : IsCompact (Θ '' compactPiece N M α C) :=
    hpiece.image_of_continuousOn (Θ.continuousOn.mono hsrc)
  have hL : IsCompact (inclPoint N '' (Θ '' compactPiece N M α C)) :=
    hY.image (continuous_inclPoint N)
  have hzero : ∀ p ∈ compactImage J Θ M α C, ∀ j, N ≤ j → p.1.1 j = 0 := by
    rintro _ ⟨-, q, -, rfl⟩ j hj
    simp [inclPoint, not_lt.2 hj]
  set W : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l') :=
    {q | (q.1.2, q.2) ∈ J.box}
  have hW : IsOpen W := J.isOpen_box.preimage (by fun_prop)
  set V : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l') :=
    {q | q.1.2 ∈ interior C}
  have hV : IsOpen V := isOpen_interior.preimage (by fun_prop)
  let Θ' := Θ.restrOpen V hV
  set S : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l') :=
    Prod.map id α ⁻¹' (inclPoint N ⁻¹' M)
  have hS : IsFibrewiseSubmanifold n S := hfam.preimage α.continuous
  have himage : IsFibrewiseSubmanifold n (Θ' '' (S ∩ Θ'.source)) :=
    hS.image_inter_source Θ' (fun q hq ↦ hsnd q hq.1) (hs.mono inter_subset_left)
      (hs'.mono inter_subset_left)
  have hloc : ∀ q ∈ W,
      (q ∈ inclPoint N ⁻¹' compactImage J Θ M α C ↔ q ∈ Θ' '' (S ∩ Θ'.source)) := by
    intro q hq
    refine mem_preimage_compactImage.trans ⟨fun ⟨_, x, hx, hxq⟩ ↦ ?_, fun ⟨x, hx, hxq⟩ ↦ ?_⟩
    · refine ⟨x, ⟨hx.1, hsrc hx, hint x hx ?_⟩, hxq⟩
      rw [hxq, show x.2 = q.2 by rw [← hsnd x (hsrc hx), hxq]]
      exact hq
    · exact ⟨hq, x, ⟨hx.1, interior_subset hx.2.2⟩, hxq⟩
  have hchart : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' compactImage J Θ M α C) := by
    refine IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_
    have hqW : q ∈ W := (mem_preimage_compactImage.1 hq).1
    exact ⟨_, W, himage, (hloc q hqW).1 hq, hW, hqW, hloc⟩
  have hbdd : Bornology.IsBounded ((fun p : Point n l' ↦ p.1.1) '' compactImage J Θ M α C) := by
    refine (Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_)
    refine ((hL.image ((continuous_apply j).comp
      (continuous_fst.comp continuous_fst))).isBounded).subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp.2, rfl⟩
  have hclosed : ∀ p ∈ closure (compactImage J Θ M α C), timeParam p ∈ J.box →
      p ∈ compactImage J Θ M α C := fun p hp hbox ↦
    ⟨hbox, closure_minimal inter_subset_right hL.isClosed hp⟩
  refine
    { mem_box := fun p hp ↦ hp.1
      exists_chart := ⟨N, hzero, hchart⟩
      isClosed := hclosed
      proper := fun K hK hKJ ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKJ
      bounded := hbdd
      submersive := fun p hp j t ht w ↦ ?_ }
  obtain ⟨hbox, z, ⟨q, hq, rfl⟩, rfl⟩ := hp
  have hq2 : (Θ q).2 = q.2 := hsnd q (hsrc hq)
  have hqbox : ((Θ q).1.2, q.2) ∈ J.box := hq2 ▸ hbox
  obtain ⟨v, hv, hvw⟩ := hsub q hq hqbox j t (by simpa [inclPoint, hq2] using ht) w
  refine ⟨inclLinear n N (fibreDeriv (fun x ↦ (Θ x).1) q v), ?_, hvw⟩
  rw [verticalTangent_inclPoint hzero]
  refine ⟨_, ?_, rfl⟩
  exact map_fibreDeriv_le_compactImage hsrc hsnd hs hq (hint q hq hqbox) hqbox ⟨v, hv, rfl⟩

end Canon.Bordism
