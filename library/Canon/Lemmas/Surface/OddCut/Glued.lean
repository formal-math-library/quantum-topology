/-
Every compact subset of a surface lies in the image of a compact oriented surface whose boundary
circles are glued.
-/
import Canon.Lemmas.Manifold.OddFunction
import Canon.Lemmas.Manifold.OddFunctionConnected
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Lemmas.Manifold.OrientationCover.TwoSided
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.ConnectedSublevel
import Canon.Lemmas.Surface.OddCut.Band
import Canon.Lemmas.Surface.OddCut.Circles
import Canon.Lemmas.Surface.OddCut.Domain

/-!
# Compact pieces of a surface as oriented surfaces with glued boundary circles

Let `M` be a connected σ-compact Hausdorff surface without boundary, orientable or not.  Every
compact subset of `M` lies in the image of a compact connected oriented surface `P` with boundary
under a continuous map `q` which glues some of the boundary circles of `P` and is injective
otherwise: a circle is folded by the antipodal map, or two circles are glued to each other
(`Surface.IsCircleGluing`).  If no boundary circle stays free, `q` is onto.

## Implementation notes

The proof chains the following steps.  Let `p : F → M` be the orientation double cover, an
oriented surface with the free involution `τ` (`Surface.exists_orientation_double_cover`).

* There is a proper smooth function `f` on `M` with a regular value `c` such that the sublevel
  set `f ≤ c` is connected and contains the compact set (`Surface.exists_connected_sublevel`).
* No circle of the level `f ∘ p = c` is preserved by `τ`, so there is a smooth odd function
  on `F` equal to `1` or `-1` near the level
  (`Surface.exists_contMDiff_antiInvariant_of_regular`); its zeros in the sublevel set can be
  made regular (`Manifold.exists_contMDiff_antiInvariant_regular`), and then its nonnegative
  part `{φ ≥ 0, f ∘ p ≤ c}` can be made connected
  (`Manifold.exists_contMDiff_antiInvariant_isConnected_of_range`).
* The nonnegative part is the image of a bordism `W` (`Surface.exists_bordism_oddCut`), a
  connected oriented surface with boundary, which `p` maps onto the sublevel set `f ≤ c`.  Two
  points of `W` have the same image exactly when they are exchanged by `τ`, which happens on the
  zero circles of `φ` only; these are folded or exchanged in pairs by `τ`
  (`Surface.OddCut.exists_gluingCircles`, `Surface.OddCut.isCircleGluing_comp`).

## Main results

* `Surface.exists_glued_domain`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace Surface

/-- **Compact pieces of a surface are oriented surfaces with glued boundary circles.**  Let `M`
be a connected σ-compact Hausdorff surface without boundary and `K` a compact subset of `M`.
There are a compact oriented surface `P` of some type `(g, a + 2 b + d, 0)`, with boundary
circles `γfold i`, `γtube i s` and `γfree i`, and a continuous map `q : P → M` whose image
contains `K`, which glues the antipodal points of each circle `γfold i` and the two circles
`γtube i false` and `γtube i true` of each tube, and identifies no other points.  If there is no
free circle, `q` is onto. -/
theorem exists_glued_domain {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] {K : Set M} (hK : IsCompact K) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P) (g a b d : ℕ)
      (γfold : Fin a → Circle → P) (γtube : Fin b → Bool → Circle → P)
      (γfree : Fin d → Circle → P) (q : P → M),
      IsOfType P g (a + 2 * b + d) 0 ∧ IsCircleGluing γfold γtube γfree q ∧ K ⊆ range q ∧
        (d = 0 → range q = univ) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨F, _, _, _, _, _, _, o, p, τ, hp, hpl, hps, hτ, hinv, hfree, hpτ, hfib, hpp, -, -,
    hcov, -⟩ := exists_orientation_double_cover M
  obtain ⟨f, c, hf, hproper, hreg, hKc, hconn⟩ := exists_connected_sublevel o hp hpl hps hpp hK
  -- the function on the cover
  have hf'c : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (f ∘ p) := hf.comp hp
  have hf'τ : ∀ x, (f ∘ p) (τ x) = (f ∘ p) x := fun x => congrArg f (hpτ x)
  have hproper' : ∀ a, IsCompact ((f ∘ p) ⁻¹' Iic a) := fun a => hpp _ (hproper a)
  have hreg' : ∀ x, (f ∘ p) x = c → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (f ∘ p) x ≠ 0 := fun x hx =>
    Manifold.mfderiv_comp_ne_zero_of_isLocalDiffeomorphAt hn (hpl x) (hf.mdifferentiableAt hn)
      (hreg (p x) hx)
  -- the sublevel set in the cover
  have hKτ : ∀ x ∈ (f ∘ p) ⁻¹' Iic c, τ x ∈ (f ∘ p) ⁻¹' Iic c := fun x hx => by
    show (f ∘ p) (τ x) ≤ c
    rw [hf'τ]
    exact hx
  have hKne : ((f ∘ p) ⁻¹' Iic c).Nonempty := by
    obtain ⟨y, hy⟩ := hconn.nonempty
    obtain ⟨x, rfl⟩ := hps y
    exact ⟨x, hy⟩
  have hlev : frontier ((f ∘ p) ⁻¹' Iic c) ⊆ (f ∘ p) ⁻¹' {c} := by
    refine (hf'c.continuous.frontier_preimage_subset _).trans ?_
    rw [frontier_Iic]
  -- an odd function equal to `± 1` near the level, then with regular zeros
  obtain ⟨φ₀, η₀, hη₀, hφ₀, hanti₀, hφ₀1⟩ := exists_contMDiff_antiInvariant_of_regular o hτ hinv
    hfree hcov hf'c hf'τ hproper' hreg'
  have hcont : Continuous fun x => |(f ∘ p) x - c| :=
    continuous_abs.comp (hf'c.continuous.sub continuous_const)
  obtain ⟨φ₁, hφ₁, hanti₁, hev₁, -, -, hreg₁⟩ :=
    Manifold.exists_contMDiff_antiInvariant_regular (I := 𝓡∂ 2)
      (fun x => BoundarylessManifold.isInteriorPoint' x) hτ hinv hfree hφ₀ hanti₀
      (C := {x | |(f ∘ p) x - c| ≤ η₀ / 2}) (O := {x | |(f ∘ p) x - c| < η₀})
      (K := (f ∘ p) ⁻¹' Iic c) (isClosed_le hcont continuous_const)
      (isOpen_lt hcont continuous_const)
      (fun x hx => lt_of_le_of_lt (show |(f ∘ p) x - c| ≤ η₀ / 2 from hx) (half_lt_self hη₀))
      (fun x hx => by
        rcases hφ₀1 x (le_of_lt (show |(f ∘ p) x - c| < η₀ from hx)) with h | h <;> rw [h] <;>
          norm_num)
      (hproper' c) one_pos
  have hφ₁1 : ∀ x, |(f ∘ p) x - c| ≤ η₀ / 2 → φ₁ x = 1 ∨ φ₁ x = -1 := fun x hx => by
    have h1 : φ₁ x = φ₀ x := hev₁.self_of_nhdsSet x hx
    rw [h1]
    exact hφ₀1 x (hx.trans (half_le_self hη₀.le))
  -- the domain of this function, and a function with a connected domain
  obtain ⟨L₁, W₁, j₁, b₁, hj₁, -, hj₁r, -, -, -, -, -, -⟩ :=
    exists_bordism_oddCut o hf'c hφ₁ hproper' (half_pos hη₀) hreg' hφ₁1 fun x hx => hreg₁ x hx
  obtain ⟨ψ, hψ, hantiψ, hregψ, -, hevψ, hconnψ⟩ :=
    Manifold.exists_contMDiff_antiInvariant_isConnected_of_range hτ hinv hφ₁ hanti₁ hKne
      (fun A B hA hB hAτ _ hAB hAne hBne =>
        nonempty_inter_of_isPreconnected_image hp.continuous hps hfib hconn.isPreconnected
          (hproper' c) hA hB hAτ hAB hAne hBne)
      hKτ hreg₁ (isClosed_singleton.preimage hf'c.continuous) hlev
      (fun x hx => le_of_eq (show (f ∘ p) x = c from hx))
      (fun x hx => by
        rcases hφ₁1 x (by
          rw [show (f ∘ p) x = c from hx, sub_self, abs_zero]
          exact (half_pos hη₀).le) with h | h <;> rw [h] <;> norm_num)
      hj₁.continuous (by rw [hj₁r]; ext x; exact and_comm)
  obtain ⟨U, hUo, hLU, hU⟩ := mem_nhdsSet_iff_exists.1 hevψ
  obtain ⟨η₂, hη₂, hband⟩ := exists_band_subset hf'c.continuous hproper' hUo hLU
  have hη : 0 < min (η₀ / 2) η₂ := lt_min (half_pos hη₀) hη₂
  have hψ1 : ∀ x, |(f ∘ p) x - c| ≤ min (η₀ / 2) η₂ → ψ x = 1 ∨ ψ x = -1 := fun x hx => by
    have h1 : ψ x = φ₁ x ∨ ψ x = -φ₁ x := hU (hband x (hx.trans (min_le_right _ _)))
    rcases hφ₁1 x (hx.trans (min_le_left _ _)) with h2 | h2 <;> rcases h1 with h1 | h1 <;>
      rw [h1, h2] <;> simp
  obtain ⟨L, W, j, b, hj, hji, hjr, -, -, hb, hbi, hbr, hjb⟩ :=
    exists_bordism_oddCut o hf'c hψ hproper' hη hreg' hψ1 fun x hx => hregψ x hx
  have hjb' : ∀ y, j (Colouring.outMap W y) = b y := fun y =>
    hjb (Manifold.halfLineMk 0, y) (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  -- the domain is connected
  have hWc : ConnectedSpace W.carrier := by
    have hemb : Topology.IsClosedEmbedding j := hj.continuous.isClosedEmbedding hji
    have h1 : IsConnected (range j) := by
      rw [hjr]
      have h2 : {x | 0 ≤ ψ x ∧ (f ∘ p) x ≤ c} = (f ∘ p) ⁻¹' Iic c ∩ {x | 0 ≤ ψ x} := by
        ext x
        exact and_comm
      rw [h2]
      exact hconnψ
    rw [← image_univ] at h1
    exact connectedSpace_iff_univ.2 ⟨image_nonempty.1 h1.nonempty,
      hemb.isInducing.isPreconnected_image.1 h1.isPreconnected⟩
  -- the boundary circles
  have hjmem : ∀ w, 0 ≤ ψ (j w) ∧ (f ∘ p) (j w) ≤ c := fun w => by
    have h1 : j w ∈ range j := mem_range_self w
    rw [hjr] at h1
    exact h1
  have hbmem : ∀ y, (ψ (b y) = 0 ∧ (f ∘ p) (b y) ≤ c) ∨ (ψ (b y) = 1 ∧ (f ∘ p) (b y) = c) :=
    fun y => by
      have h1 : b y ∈ range b := mem_range_self y
      rw [hbr] at h1
      exact h1
  obtain ⟨a, b', d, γfold, γtube, γfree, hcard, hγc, hγi, hγp, hγd, hγs, hfold, htube,
    hfreeψ⟩ := OddCut.exists_gluingCircles hb hbi hjb' hτ.continuous hinv hfree hψ.continuous
      hantiψ (fun y => (hbmem y).imp And.left And.left) fun y hy => by
        have h1 : τ (b y) ∈ {x | ψ x = 0 ∧ (f ∘ p) x ≤ c} ∪ {x | ψ x = 1 ∧ (f ∘ p) x = c} := by
          refine Or.inl ⟨by rw [hantiψ, hy, neg_zero], ?_⟩
          rw [hf'τ]
          rcases hbmem y with h | h
          · exact h.2
          · exact h.2.le
        rw [← hbr] at h1
        exact h1
  have hglue : IsCircleGluing γfold γtube γfree (p ∘ j) :=
    OddCut.isCircleGluing_comp hp.continuous hpτ hfib hj.continuous hji hantiψ
      (fun w => (hjmem w).1)
      (fun w hw => by
        have h1 : j w ∈ {x | ψ x = 0 ∧ (f ∘ p) x ≤ c} ∪ {x | ψ x = 1 ∧ (f ∘ p) x = c} :=
          Or.inl ⟨hw, (hjmem w).2⟩
        rw [← hbr] at h1
        obtain ⟨y, hy⟩ := h1
        exact ⟨y, hji (by rw [hjb', hy])⟩)
      hγc hγi hγp hγd hγs hfold htube hfreeψ
  -- the image of the domain
  have hrange : range (p ∘ j) = f ⁻¹' Iic c := by
    rw [range_comp, hjr]
    ext y
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hps y
      rcases le_total 0 (ψ x) with h0 | h0
      · exact ⟨x, ⟨h0, hy⟩, rfl⟩
      · refine ⟨τ x, ⟨by rw [hantiψ]; linarith, ?_⟩, hpτ x⟩
        show (f ∘ p) (τ x) ≤ c
        rw [hf'τ]
        exact hy
  refine ⟨W.carrier, inferInstance, inferInstance, inferInstance,
    BordismB.genus W (ConnectedComponents.mk (Classical.arbitrary W.carrier)), a, b', d, γfold,
    γtube, γfree, p ∘ j, ?_, hglue, ?_, fun hd => ?_⟩
  · have h1 := BordismB.isOfType_carrier_of_connectedSpace W
      (ConnectedComponents.mk (Classical.arbitrary W.carrier))
    have h2 : Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun k => by
        obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe k
        exact isEmptyElim x⟩
    rw [h2, zero_add, hcard] at h1
    exact h1
  · rw [hrange]
    exact fun x hx => le_of_lt (show f x < c from hKc hx)
  · -- without free circles the level is empty, so the sublevel set is open and closed
    subst hd
    have key : ∀ x, (f ∘ p) x = c → ψ x ≠ 1 := by
      intro x hx h1
      have h2 : x ∈ {x | ψ x = 0 ∧ (f ∘ p) x ≤ c} ∪ {x | ψ x = 1 ∧ (f ∘ p) x = c} :=
        Or.inr ⟨h1, hx⟩
      rw [← hbr] at h2
      obtain ⟨y, rfl⟩ := h2
      obtain ⟨k, z, hk⟩ := hγs y
      have h3 : ψ (j (gluingCircles γfold γtube γfree k z)) = 1 := by
        rw [← hk, hjb']
        exact h1
      rcases k with i | ⟨i, s⟩ | i
      · rw [show gluingCircles γfold γtube γfree (Sum.inl i) z = γfold i z from rfl,
          (hfold i z).1] at h3
        norm_num at h3
      · rw [show gluingCircles γfold γtube γfree (Sum.inr (Sum.inl (i, s))) z = γtube i s z
          from rfl, (htube i s z).1] at h3
        norm_num at h3
      · exact i.elim0
    have hlevel : ∀ x, (f ∘ p) x ≠ c := by
      intro x hx
      rcases hψ1 x (by rw [hx, sub_self, abs_zero]; exact hη.le) with h | h
      · exact key x hx h
      · exact key (τ x) ((hf'τ x).trans hx) (by rw [hantiψ, h, neg_neg])
    rw [hrange]
    have hopen : f ⁻¹' Iic c = f ⁻¹' Iio c := by
      ext y
      obtain ⟨x, rfl⟩ := hps y
      exact ⟨fun h => lt_of_le_of_ne (show f (p x) ≤ c from h) (hlevel x),
        fun h => le_of_lt (show f (p x) < c from h)⟩
    exact IsClopen.eq_univ ⟨isClosed_Iic.preimage hf.continuous,
      hopen ▸ isOpen_Iio.preimage hf.continuous⟩ hconn.nonempty

end Surface
