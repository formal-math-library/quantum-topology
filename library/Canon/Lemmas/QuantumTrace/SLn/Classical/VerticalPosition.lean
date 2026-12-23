/-
Short-piece position of a vertically framed knot on a triangulated surface.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.ShortPosition
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalWebs
import Canon.Lemmas.QuantumTrace.Classical.Heights

/-!
# Short-piece position of a vertically framed knot

A vertically framed knot over a closed curve of a surface with a smooth ideal triangulation is
isotopic to one over a curve in short-piece position, with heights at which, of two pieces that
meet, one lies wholly above the other and at which the crossings of the edges have pairwise
different heights.  This is the position in which the trace is a state sum over the pieces.

## Main statements

* `Surface.IdealTriangulation.exists_isotopic_isVerticalKnot_short`: the position.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}
  {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}

/-- If among the pieces of a cut of the line of period `1` some lie wholly below others for a
continuous height of period `1`, they do so by a common positive margin. -/
private theorem exists_pos_margin {m : ℕ} (hm : 0 < m) {t : ℤ → ℝ} (ht : StrictMono t)
    (htm : ∀ j, t (j + m) = t j + 1) {h : ℝ → ℝ} (hh : Continuous h) (hper : Periodic h 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ j j' : ℤ,
      (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), h u < h u') →
      ∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), h u + 2 * r < h u' := by
  have himg : ∀ j : ℤ, h '' Icc (t (j + m)) (t (j + m + 1)) = h '' Icc (t j) (t (j + 1)) := by
    intro j
    rw [show j + (m : ℤ) + 1 = j + 1 + m by ring, htm, htm]
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        (hper (u - 1)).symm.trans (by rw [sub_add_cancel])⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u + 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hper u⟩
  obtain ⟨δ, hδ, hδle⟩ := Skein.exists_pos_forall_pos_le_of_finite
    (Skein.finite_range_comp_of_forall_add_eq hm
      (G := fun j : ℤ => h '' Icc (t j) (t (j + 1))) himg
      (fun A B => sInf B - sSup A) (fun p : ℤ × ℤ => p))
  refine ⟨δ / 4, by positivity, fun j j' hjj u hu u' hu' => ?_⟩
  have hne : ∀ i, (Icc (t i) (t (i + 1))).Nonempty :=
    fun i => nonempty_Icc.2 (ht (lt_add_one i)).le
  obtain ⟨u₀, hu₀, e₀⟩ := isCompact_Icc.exists_sSup_image_eq (hne j) hh.continuousOn
  obtain ⟨u₁, hu₁, e₁⟩ := isCompact_Icc.exists_sInf_image_eq (hne j') hh.continuousOn
  have h1 := hδle _ ⟨(j, j'), rfl⟩ (by
    dsimp only
    rw [e₀, e₁]
    linarith [hjj u₀ hu₀ u₁ hu₁])
  have h2 : h u ≤ sSup (h '' Icc (t j) (t (j + 1))) :=
    le_csSup (isCompact_Icc.bddAbove_image hh.continuousOn) (mem_image_of_mem h hu)
  have h3 : sInf (h '' Icc (t j') (t (j' + 1))) ≤ h u' :=
    csInf_le (isCompact_Icc.bddBelow_image hh.continuousOn) (mem_image_of_mem h hu')
  linarith

/-- **Short-piece position of a vertically framed knot.**  Let `W` be a vertically framed knot
over the closed curve `α` on a Hausdorff surface with a smooth ideal triangulation, such that the
component of `α` in the interior meets an interior edge.  There are a diffeomorphism `φ`,
smoothly isotopic to the identity and preserving every orientation, a cut structure of `φ ∘ α`,
smooth heights `η` of period `1` and a web `W'` isotopic to `W` such that: `W'` is the vertically
framed knot over `φ ∘ α` with the heights `η`; `φ ∘ α` stays in the interior, crosses the edges
transversally and is injective on the union of any two consecutive pieces; the heights at two
crossings differ by more than `1`; and of two pieces which meet at parameters that do not differ
by an integer, one lies above the other by more than `1` at all their parameters. -/
theorem exists_isotopic_isVerticalKnot_short [T2Space S] (hlam : lam.IsSmooth (𝓡∂ 2) o)
    {W : Skein.FramedWeb (𝓡∂ 2) S n} {α : C(AddCircle (1 : ℝ), S)} (hW : W.IsVerticalKnot α)
    (hw : ∃ e, ¬ lam.IsBoundaryEdge e ∧ (lam.edgeSet e ∩
      connectedComponentIn ((𝓡∂ 2).interior S) (α ((0 : ℝ) : AddCircle (1 : ℝ)))).Nonempty) :
    ∃ (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (m : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ) (η : ℝ → ℝ) (W' : Skein.FramedWeb (𝓡∂ 2) S n),
      let γ : ℝ → S := fun s => φ (α (s : AddCircle (1 : ℝ)))
      ((∀ o' : Manifold.Orientation (𝓡∂ 2) S, o'.Preserves o' φ) ∧
        Manifold.IsSmoothlyIsotopicRefl φ ∧ (∀ s, γ s ∈ (𝓡∂ 2).interior S) ∧
        lam.IsEdgeTransverse γ ∧ lam.IsCutStructure γ m t f a b y ∧
        (∀ j, InjOn γ (Icc (t j) (t (j + 2))))) ∧
      (ContDiff ℝ ∞ η ∧ Periodic η 1 ∧
        (∀ j j' : ℤ, (¬ ∃ k : ℤ, j' = j + k * m) → 1 < |η (t j) - η (t j')|) ∧
        ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
          γ s = γ s' → (∃ k : ℤ, s' = s + k) ∨
            (∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), η v + 1 < η v') ∨
            ∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), η v' + 1 < η v) ∧
      W.Isotopic W' ∧ W'.IsVerticalKnot ((φ.toHomeomorph : C(S, S)).comp α) ∧
      W'.frames = Skein.webFrames (fun _ : Fin 1 => Skein.verticalCurve (𝓡∂ 2) γ η)
        (Fin.elim0 : Fin 0 → _) ∧
      W'.vertices = ∅ ∧ ∀ k, W'.states k = ∅ := by
  obtain ⟨hγ, hreg, hint, h, hh, hhp, hsep, hfr, hv, hst⟩ := hW.exists_heights
  set γ₀ : ℝ → S := fun t => α (t : AddCircle (1 : ℝ)) with hγ₀
  have hper : Periodic γ₀ 1 := fun s => by simp [hγ₀]
  obtain ⟨φ, m, t, f, a, b, y, hφo, hφi, hint', htr, hcut, hinj, hord⟩ :=
    lam.exists_diffeomorph_isCutStructure_short_of_interior hlam hγ hper hreg hint hw
      hh.continuous hhp (c := 0) fun s s' e => by
        by_cases hk : ∃ k : ℤ, s' = s + k
        · exact Or.inl hk
        · exact Or.inr (abs_pos.2 (sub_ne_zero.2 fun e' => hk (hsep s s' e e')))
  obtain ⟨r, hr, hmargin⟩ := exists_pos_margin hcut.pos hcut.strictMono hcut.t_add
    hh.continuous hhp
  obtain ⟨η, hη, hηp, hηt, hηo⟩ := Skein.exists_contDiff_heights_of_strictMono hcut.pos
    hcut.strictMono hcut.t_add hh hhp hr (one_half_pos : (0 : ℝ) < 1 / 2)
  set γ : ℝ → S := fun s => φ (γ₀ s) with hγdef
  have hγsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := φ.contMDiff.comp hγ
  have hγp : Periodic γ 1 := fun s => congrArg φ (hper s)
  have hγreg : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0 := fun s hz => by
    refine hreg s (ContinuousLinearMap.ext_ring ?_)
    refine (φ.mfderivToContinuousLinearEquiv (by simp) (γ₀ s)).injective ?_
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) s (φ.contMDiff.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ₀ s)
    rw [show (⇑φ ∘ γ₀) = γ from rfl, hz] at h2
    exact (congr($h2 (1 : ℝ))).symm.trans (map_zero _).symm
  have hpieces : ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
      γ s = γ s' → (∃ k : ℤ, s' = s + k) ∨
        ((∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), η v + 1 < η v') ∧
          h s < h s') ∨
        ((∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), η v' + 1 < η v) ∧
          h s' < h s) := by
    intro j j' s hs s' hs' e
    rcases hord j j' s hs s' hs' (φ.injective e) with hk | hlt | hlt
    · exact Or.inl hk
    · simp only [add_zero] at hlt
      have h1 := hηo j j' (hmargin j j' hlt)
      exact Or.inr (Or.inl ⟨fun v hv v' hv' => by linarith [h1 v hv v' hv'],
        hlt s hs s' hs'⟩)
    · simp only [add_zero] at hlt
      have h1 := hηo j' j (hmargin j' j fun u hu u' hu' => hlt u' hu' u hu)
      exact Or.inr (Or.inr ⟨fun v hv v' hv' => by linarith [h1 v' hv' v hv],
        hlt s hs s' hs'⟩)
  have horder : ∀ s s', γ s = γ s' →
      (∃ k : ℤ, s' = s + k) ∨ (h s < h s' ∧ η s < η s') ∨ (h s' < h s ∧ η s' < η s) := by
    intro s s' e
    obtain ⟨j, hj⟩ := hcut.exists_mem_Ico s
    obtain ⟨j', hj'⟩ := hcut.exists_mem_Ico s'
    have hsI := Ico_subset_Icc_self hj
    have hsI' := Ico_subset_Icc_self hj'
    rcases hpieces j j' s hsI s' hsI' e with hk | ⟨hη', hlt⟩ | ⟨hη', hlt⟩
    · exact Or.inl hk
    · exact Or.inr (Or.inl ⟨hlt, by linarith [hη' s hsI s' hsI']⟩)
    · exact Or.inr (Or.inr ⟨hlt, by linarith [hη' s hsI s' hsI']⟩)
  have hp₁ : Skein.IsWebParam n (fun _ : Fin 1 => Skein.verticalCurve (𝓡∂ 2) γ h)
      (Fin.elim0 : Fin 0 → _) :=
    Skein.isWebParam_verticalCurve hγsm hh hγp hhp hγreg hint'
      fun s s' e e' => hsep s s' (φ.injective e) e'
  have hp₂ : Skein.IsWebParam n (fun _ : Fin 1 => Skein.verticalCurve (𝓡∂ 2) γ η)
      (Fin.elim0 : Fin 0 → _) :=
    Skein.isWebParam_verticalCurve hγsm hη hγp hηp hγreg hint' fun s s' e e' => by
      rcases horder s s' e with hk | ⟨-, hlt⟩ | ⟨-, hlt⟩
      · exact hk
      · exact absurd e' hlt.ne
      · exact absurd e' hlt.ne'
  obtain ⟨W₁, hfr₁, hv₁, hst₁⟩ := Skein.exists_framedWeb_verticalCurve hp₁
  obtain ⟨W₂, hfr₂, hv₂, hst₂⟩ := Skein.exists_framedWeb_verticalCurve hp₂
  have hd₁ : W.Deformation W₁ := Skein.FramedWeb.deformation_of_isSmoothlyIsotopicRefl hφi hγ
    hper hreg hint hh hhp hsep hfr hv hst hfr₁ hv₁ hst₁
  have hd₂ : W₁.Deformation W₂ := Skein.FramedWeb.deformation_of_order hγsm hγp hγreg hint' hh
    hhp hη hηp horder hfr₁ hv₁ hst₁ hfr₂ hv₂ hst₂
  refine ⟨φ, m, t, f, a, b, y, η, W₂, ⟨hφo, hφi, hint', htr, hcut,
      fun j => φ.injective.comp_injOn (hinj j)⟩,
    ⟨hη, hηp, fun j j' hjj => by linarith [hηt j j' hjj],
      fun j j' s hs s' hs' e => (hpieces j j' s hs s' hs' e).imp_right
        (Or.imp And.left And.left)⟩,
    (Relation.EqvGen.rel _ _ hd₁).trans _ _ _ (Relation.EqvGen.rel _ _ hd₂), ?_, hfr₂, hv₂, hst₂⟩
  exact Skein.FramedWeb.isVerticalKnot_of_verticalCurve (fun s => rfl) hp₂ hfr₂ hv₂ hst₂

end Surface.IdealTriangulation
