/-
The curves of two normal systems whose numbers of points differ by a slide across a vertex
correspond, and corresponding curves are freely homotopic in the closed surface.
-/
import Canon.Lemmas.Surface.VertexSlide.TrackBijection
import Canon.Lemmas.Surface.VertexSlide.Block
import Canon.Lemmas.Surface.NormalCurve.PieceHomotopy
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Lemmas.Surface.NormalCurvePieces

/-!
# Tracking a slide across a vertex

Let `lam` be a smooth ideal triangulation of the complement `U` of the vertices of a
triangulation `T` of a closed surface `S`, and let two normal curve systems of `lam` have
numbers of points on the edges which differ by the slide of a run across a vertex
(`Surface.IsSlideRun`, `Surface.slideShift`).  Then the curves of the two systems correspond
one to one, and corresponding curves, the second run forwards or backwards, are freely
homotopic in `S`.

The curves which avoid the strand of the run have partners which run through the same faces
and sides, and are homotopic to them in `U` already.  The curve through the strand and its
partner run through the same faces and sides outside the strand, where the first runs through
the old block and the second through the new block; they are homotopic in `S`, across the
vertex (`Surface.loopHomotopic_of_slide_block`).

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_equiv_loopHomotopic_of_slide`: the curves
  of two normal systems which differ by a slide correspond, up to free homotopy in the closed
  surface.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

namespace Surface

open IdealRealization

variable {F E : Type*}

section Slide

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

namespace IdealTriangulation

/-- **Every curve has a partner which is homotopic to it in the closed surface.**  For two cut
normal systems of the punctured surface whose numbers of points differ by a slide, and the
curve of the first through the strand of the run, cut so that it starts with the strand: every
curve of the first system has a partner in the second, and the two curves, each run forwards
or backwards, are freely homotopic in the closed surface. -/
theorem IsNormalSystem.exists_isSlidePartner_loopHomotopic {V : Set S}
    {T : PuncturedIdealTriangulation S V F E} {U : Opens S} {lam : IdealTriangulation U F E}
    (hside : lam.side = T.side)
    (hface : ∀ (f : F) (x : idealTriangle), (lam.faceMap f x : S) = T.faceMap f (toSimplex x))
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {n n' : ℕ} {γ : Fin n → ℝ → U}
    {γ' : Fin n' → ℝ → U} (hn : lam.IsNormalSystem γ) (hn' : lam.IsNormalSystem γ')
    {K : Fin n → ℕ} {Tc : Fin n → ℤ → ℝ} {G : Fin n → ℤ → F} {A B : Fin n → ℤ → Fin 3}
    {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (Tc i) (G i) (A i) (B i) (Y i))
    {K' : Fin n' → ℕ} {Tc' : Fin n' → ℤ → ℝ} {G' : Fin n' → ℤ → F}
    {A' B' : Fin n' → ℤ → Fin 3} {Y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (Tc' i) (G' i) (A' i) (B' i) (Y' i))
    {x : F → Fin 3 → ℕ}
    (hx : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    {c : F × Fin 3} {m : ℕ} (hrun : IsSlideRun (cornerPerm lam.sideLeTwo hb) x c m)
    (hx' : ∀ g k, ((lam.sideParams (⋃ i, range (γ' i)) g k).ncard : ℤ) =
      (x g k + x g (k + 1) : ℕ) + slideShift (cornerPerm lam.sideLeTwo hb) c m (g, k) +
        slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side g k))
    {i₀ : Fin n} {ε₀ : ℝ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1) {R : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (h₀ : lam.IsCutCurveOf (⋃ i, range (γ i)) (fun s => γ i₀ (ε₀ * s)) (m + 2 + R) t f a b y)
    (hold : ∀ k : ℕ, k ≤ m + 1 → lam.cutState (⋃ i, range (γ i)) t f a y k =
      slideOld (cornerPerm lam.sideLeTwo hb) x c k)
    (hout : lam.cutState (⋃ i, range (γ i)) t f a y (m + 2 : ℕ) =
      slideOut lam.side (cornerPerm lam.sideLeTwo hb) x c m) (i : Fin n) :
    ∃ i' : Fin n', lam.IsSlidePartner γ γ' (cornerPerm lam.sideLeTwo hb) x c m i i' ∧
      ∃ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
        LoopHomotopic (fun s => (γ i (ε₁ * s) : S)) fun s => (γ' i' (ε₂ * s) : S) := by
  by_cases hi : i = i₀
  · -- the curve through the strand: its partner runs through the new block
    subst hi
    obtain ⟨i', ε, t', f', a', b', y', hε, hpart, hcut', e0, enew, erest⟩ :=
      IsNormalSystem.exists_isSlidePartner_of_block hb hx hrun hx' hn' hcs' hε₀ h₀ hold hout
    refine ⟨i', hpart, ε₀, ε, hε₀, hε, ?_⟩
    have hle := hrun.le
    refine loopHomotopic_of_slide_block hside hface hb hrun.le x
      (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) h₀.cut hcut' rfl (by omega)
      (fun k hk => ?_) e0 enew erest
    have e := hold k hk
    have e1 : f k = (slideOld (cornerPerm lam.sideLeTwo hb) x c k).1 :=
      congrArg (fun P : F × Fin 3 × ℕ => P.1) e
    have e2 : a k = (slideOld (cornerPerm lam.sideLeTwo hb) x c k).2.1 :=
      congrArg (fun P : F × Fin 3 × ℕ => P.2.1) e
    rw [e1, e2]
  · -- another curve: its partner runs through the same faces and sides
    obtain ⟨i', ε, t', y', hε, hpart, hcut'⟩ :=
      IsNormalSystem.exists_isSlidePartner_of_ne hb hx hrun hx' hn hn' hcs hcs' hε₀ h₀ hold hi
    refine ⟨i', hpart, 1, ε, Or.inl rfl, hε, ?_⟩
    have hc : Continuous (γ i) := (hn.contMDiff i).continuous
    have hc' : Continuous fun s => γ' i' (ε * s) :=
      (hn'.contMDiff i').continuous.comp (continuous_const.mul continuous_id)
    have hH := ((hcs i).loopHomotopic hc hc' (hn.periodic i)
      (hn'.toIsCurveSystem.periodic_mul i' hε) hcut').comp continuous_subtype_val
    simp only [one_mul]
    exact hH

/-- **The curves of two normal systems which differ by a slide correspond, up to homotopy.**
Let `lam` be a smooth ideal triangulation of the complement of the vertices of a triangulation
`T` of a closed surface, with the same triangles.  The curves of two normal systems of `lam`
whose numbers of points on the edges differ by the slide of a run across a vertex correspond
one to one, and corresponding curves, the second run forwards or backwards, are freely
homotopic in the closed surface. -/
theorem IsNormalSystem.exists_equiv_loopHomotopic_of_slide [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S} {T : PuncturedIdealTriangulation S V F E}
    {U : Opens S} {lam : IdealTriangulation U F E} (hside : lam.side = T.side)
    (hface : ∀ (f : F) (x : idealTriangle), (lam.faceMap f x : S) = T.faceMap f (toSimplex x))
    (hsm : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U))
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {n n' : ℕ} {γ : Fin n → ℝ → U}
    {γ' : Fin n' → ℝ → U} (hn : lam.IsNormalSystem γ) (hn' : lam.IsNormalSystem γ')
    {x : F → Fin 3 → ℕ}
    (hx : ∀ g k, ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g k)).ncard = x g k + x g (k + 1))
    {c : F × Fin 3} {m : ℕ} (hrun : IsSlideRun (cornerPerm lam.sideLeTwo hb) x c m)
    (hx' : ∀ g k, (((⋃ i, range (γ' i)) ∩ lam.edgeSet (lam.side g k)).ncard : ℤ) =
      (x g k + x g (k + 1) : ℕ) + slideShift (cornerPerm lam.sideLeTwo hb) c m (g, k) +
        slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side g k)) :
    ∃ (τ : Fin n ≃ Fin n') (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i, LoopHomotopic (fun s => (γ i s : S)) fun s => (γ' (τ i) (ε i * s) : S) := by
  choose K Tc G A B Y hcs using fun i =>
    (hn.isEdgeTransverse i).exists_isCutStructure hsm (hn.contMDiff i) (hn.periodic i)
      (hn.exists_mem_edgeSet i)
  choose K' Tc' G' A' B' Y' hcs' using fun i =>
    (hn'.isEdgeTransverse i).exists_isCutStructure hsm (hn'.contMDiff i) (hn'.periodic i)
      (hn'.exists_mem_edgeSet i)
  have hxs : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1) :=
    fun g k => (ncard_sideParams lam _ g k).trans (hx g k)
  have hxs' : ∀ g k, ((lam.sideParams (⋃ i, range (γ' i)) g k).ncard : ℤ) =
      (x g k + x g (k + 1) : ℕ) + slideShift (cornerPerm lam.sideLeTwo hb) c m (g, k) +
        slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side g k) := fun g k => by
    rw [ncard_sideParams]
    exact hx' g k
  -- the curve through the strand of the run
  obtain ⟨i₀, ε₀, R, t, f, a, b, y, hε₀, h₀, hold, hout⟩ :=
    hn.exists_isCutCurveOf_slideOld hb hrun hcs hxs
  -- the partner of every curve
  choose τ₀ hpart ε₁ ε₂ hε₁ hε₂ hH using fun i =>
    IsNormalSystem.exists_isSlidePartner_loopHomotopic hside hface hb hn hn' hcs hcs' hxs
      hrun hxs' hε₀ h₀ hold hout i
  have hinj : Function.Injective τ₀ := fun i₁ i₂ e => by
    have h2 := hpart i₂
    rw [← e] at h2
    exact IsSlidePartner.eq_of_partner hb hxs hrun hxs' hn hcs (hpart i₁) h2
  have hsurj : Function.Surjective τ₀ := fun i' => by
    obtain ⟨i, hi⟩ :=
      IsNormalSystem.exists_forall_isSlidePartner_eq hb hxs hrun hxs' hn' hcs hcs' i'
    exact ⟨i, hi _ (hpart i)⟩
  refine ⟨Equiv.ofBijective τ₀ ⟨hinj, hsurj⟩, fun i => ε₁ i * ε₂ i, fun i => ?_, fun i => ?_⟩
  · show ε₁ i * ε₂ i = 1 ∨ ε₁ i * ε₂ i = -1
    rcases hε₁ i with h1 | h1 <;> rcases hε₂ i with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · have h1 : LoopHomotopic (fun s => ((γ i (ε₁ i * (ε₁ i * s)) : U) : S))
        fun s => ((γ' (τ₀ i) (ε₂ i * (ε₁ i * s)) : U) : S) := (hH i).comp_mul (hε₁ i)
    have e1 : (fun s => ((γ i (ε₁ i * (ε₁ i * s)) : U) : S)) = fun s => ((γ i s : U) : S) :=
      funext fun s => by
        have e : ε₁ i * (ε₁ i * s) = s := by rcases hε₁ i with h | h <;> rw [h] <;> ring
        rw [e]
    have e2 : (fun s => ((γ' (τ₀ i) (ε₂ i * (ε₁ i * s)) : U) : S)) =
        fun s => ((γ' (τ₀ i) (ε₁ i * ε₂ i * s) : U) : S) := funext fun s => by
      have e : ε₂ i * (ε₁ i * s) = ε₁ i * ε₂ i * s := by ring
      rw [e]
    rw [e1, e2] at h1
    exact h1

end IdealTriangulation

end Slide

end Surface
