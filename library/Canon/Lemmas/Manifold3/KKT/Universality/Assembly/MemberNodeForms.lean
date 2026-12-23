/-
The node and leaf forms of a Y-graph, with fixed values near its cores.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.MemberTurn
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.MemberForms
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.MemberTubes

/-!
# The forms of a Y-graph near its cores

A Y-graph has one node, and each slot of it shares its edge with one of the three leaves.  The
forms of the slots and of the leaves of an atlas of star charts differ by differentials of
functions supported in the atlas from forms with fixed values near the cores, and this change
does not alter their triple products.

## Main results

* `Manifold3.KKT.Node.exists_node_leaves`: the node and the leaves at its slots.
* `Manifold3.KKT.Node.exists_memberForms`: the forms.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Clasper
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.Node

private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : BordismB.ClosedOrientedManifold 3}
  {G : GraphClasper M.orientation (∅ : Set M.carrier)}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
  {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M.carrier}
  (h : IsAtlas M.orientation ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
  {κ : Fin G.numEdges × Bool → ℝ × ℂ → M.carrier}
  (hκ : ∀ x t (w : ℂ), ‖w‖ ≤ 1 →
    κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))

/-- The node of a Y-graph and the leaves at the other ends of the edges at its slots. -/
theorem exists_node_leaves
    (h : IsAtlas M.orientation ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ) (hY : G.IsYGraph) :
    ∃ (v : Fin G.numNodes) (l : Fin 3 → Fin G.numLeaves),
      (∀ p, (ends (Sum.inl (l p))).1 = (ends (Sum.inr (Sum.inr (v, p)))).1) ∧
      ∀ x : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3,
        ∃ p, x = Sum.inl (l p) ∨ x = Sum.inr (Sum.inr (v, p)) := by
  obtain ⟨hn, hl, hd, hconn⟩ := hY
  let v : Fin G.numNodes := ⟨0, by omega⟩
  choose q hq using exists_partnerPlace_leaf ends hd (h.connected_incidenceGraph hconn) v
  have hqi : Injective q := fun a b e => by
    have := congrArg (partnerPlace ends) ((hq a).trans
      ((congrArg (fun z => Sum.inr (Sum.inr z)) e).trans (hq b).symm))
    simpa [partnerPlace_partnerPlace] using this
  have hqs : Surjective q :=
    ((Fintype.bijective_iff_injective_and_card q).2 ⟨hqi, by simp [hn, hl]⟩).2
  choose l hql using fun p => hqs (v, p)
  have hone : ∀ v' : Fin G.numNodes, v' = v := fun v' =>
    Fin.ext (show (v' : ℕ) = 0 by have := v'.2; omega)
  refine ⟨v, l, fun p => ((ne_and_edge_eq_iff ends).2 ?_).2, fun x => ?_⟩
  · rw [← hql p, ← hq, partnerPlace_partnerPlace]
  rcases x with a | d | ⟨v', p⟩
  · exact ⟨(q a).2, Or.inl (congrArg Sum.inl (hqi
      ((Prod.ext (hone _) rfl : q a = (v, (q a).2)).trans (hql _).symm)))⟩
  · exact (Fin.cast hd d).elim0
  · exact ⟨p, Or.inr (by rw [hone v'])⟩

include h hκ

/-- The node forms and the leaf forms less the differentials of functions supported in the atlas:
they have fixed values on the solid tori around the cores, the leaf forms alone have no triple
product, and off the cores of the node the triple products are those of the node forms. -/
theorem exists_memberForms {v : Fin G.numNodes} {l : Fin 3 → Fin G.numLeaves}
    (hl : ∀ p, (ends (Sum.inl (l p))).1 = (ends (Sum.inr (Sum.inr (v, p)))).1)
    (hall : ∀ x : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3,
      ∃ p, x = Sum.inl (l p) ∨ x = Sum.inr (Sum.inr (v, p)))
    {a : ℝ} (ha : 0 < a) (ha1 : 6 * a < 1) :
    ∃ (f g : Fin 3 → M.carrier → ℝ) (θ : Fin 3 → M.carrier → 𝔼 →ₗ[ℝ] ℝ),
      (∀ p, ∀ y ∈ (nodeCore χ v p)ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (f p) y) ∧
      (∀ p y, y ∉ atlasSupport χ → f p y = 0) ∧
      (∀ p x t (w : ℂ), ‖w‖ < a → (w ≠ 0 ∨ x ≠ Sum.inr (Sum.inr (v, p))) → ∀ u : ℝ × ℂ,
        (Manifold.angularForm (𝓡 3) (nodeWinding χ v p) (κ (ends x) (t, w)) -
            Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) (f p)) (κ (ends x) (t, w)))
            ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ (ends x)) (t, w) u] =
          (if x = Sum.inr (Sum.inr (v, p)) then 1 else 0) / (2 * Real.pi) * (u.2 / w).im +
            (if x ≠ Sum.inr (Sum.inr (v, p)) ∧
                (ends x).1 = (ends (Sum.inr (Sum.inr (v, p)))).1 then
              (if twist (ends x).1 then 1 else -1) else 0) / (2 * Real.pi) * u.1) ∧
      (∀ p, ∀ y ∈ ⋃ d, χ d '' chartDomain d, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (g p) y) ∧
      (∀ p y, y ∉ atlasSupport χ → g p y = 0) ∧
      (∀ p y (u : 𝔼), θ p y u = (Manifold.angularForm (𝓡 3) (leafWinding χ (l p)) y -
        Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) (g p)) y) ![u]) ∧
      (∀ p x t (w : ℂ), ‖w‖ ≤ 2 * a → ∀ u : ℝ × ℂ,
        θ p (κ (ends x) (t, w)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ (ends x)) (t, w) u) =
          (if x = Sum.inl (l p) then 1 else 0) / (2 * Real.pi) * u.1) ∧
      (∀ y ∈ ⋃ d, χ d '' chartDomain d, ∀ u : Fin 3 → 𝔼,
        Matrix.det (Matrix.of fun i j => θ i y (u j)) = 0) ∧
      ∀ y ∈ ⋃ d, χ d '' chartDomain d, (∀ p, y ∉ nodeCore χ v p) →
        ∀ (σ : Fin 3 → ℝ) (u : Fin 3 → 𝔼),
          Matrix.det (Matrix.of fun i j => θ i y (u j) + σ i *
            (Manifold.angularForm (𝓡 3) (nodeWinding χ v i) y -
              Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) (f i)) y) ![u j]) =
            (∏ i, σ i) * nodeTriple χ v y u := by
  obtain ⟨n, e, L, T, hTe, -, -⟩ := exists_memberTube (d := 1) (S := fun _ => G)
    (κ := fun _ => κ) (U := fun _ => ⋃ d, χ d '' chartDomain d)
    (fun _ => ⟨ends, twist, χ, h, rfl, hκ⟩) fun i j hij => absurd (Subsingleton.elim i j) hij
  let c := fun x : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 =>
    e.symm ⟨0, ends x⟩
  have hTκ : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → T (c x) (t, w) = κ (ends x) (t, w) := fun x t w hw => by
    rw [hTe _ t w hw, Equiv.apply_symm_apply]
    rfl
  have hT : ∀ x t (w : ℂ), ‖w‖ ≤ 1 →
      T (c x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) :=
    fun x t w hw => (hTκ x t w hw).trans (hκ x t w hw)
  have hmove : ∀ (A : M.carrier → 𝔼 [⋀^Fin 1]→L[ℝ] ℝ) x t (w : ℂ), ‖w‖ < 1 → ∀ u : ℝ × ℂ,
      A (κ (ends x) (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ (ends x)) (t, w) u] =
        A (T (c x) (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (c x)) (t, w) u] := by
    intro A x t w hw u
    have he : κ (ends x) =ᶠ[𝓝 (t, w)] T (c x) := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖((t, w) : ℝ × ℂ).2‖ < 1 from hw)] with z hz
        using (hTκ x z.1 z.2 (le_of_lt hz)).symm
    rw [he.mfderiv_eq, he.eq_of_nhds]
  have hK : ∀ y ∉ atlasSupport χ, ∀ r ≤ (1 : ℝ), ∀ x,
      y ∉ T (c x) '' (univ ×ˢ Metric.closedBall (0 : ℂ) r) := by
    rintro y hy r hr x ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hw1 : ‖w‖ ≤ 1 := (by simpa using hw : ‖w‖ ≤ r).trans hr
    exact hy (hT x t w hw1 ▸ (atlasSupport_spec h).2.2.1 x t w hw1)
  choose f hfs hf0 hfZ hfv using fun p =>
    exists_cutoff_nodeForm h hT v p ha (show 2 * a < 1 by linarith)
  choose g hgs hg0 hgZ hgv using fun p =>
    exists_cutoff_leafForm h hT (l p) (show 0 < 3 * a by positivity)
      (show 2 * (3 * a) < 1 by linarith)
  have hsub : ∀ x, T (c x) '' (univ ×ˢ Metric.closedBall (0 : ℂ) (2 * a)) ⊆
      T (c x) '' (univ ×ˢ Metric.closedBall (0 : ℂ) (2 * (3 * a))) := fun x =>
    image_mono (prod_mono subset_rfl (Metric.closedBall_subset_closedBall (by linarith)))
  have hdet : ∀ (σ : Fin 3 → ℝ) (y : M.carrier), y ∈ (⋃ d, χ d '' chartDomain d) →
      ∀ u : Fin 3 → TangentSpace (𝓡 3) y,
        Matrix.det (Matrix.of fun i j => memberForm χ v l σ y i (u j) -
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (g i) y (u j)) -
          σ i * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (f i) y (u j))) =
        (∏ i, σ i) * nodeTriple χ v y u := fun σ y hy u =>
    (det_memberForm_sub h hT hl hall (show 2 * (3 * a) < 1 by linarith)
      (fun k z hz => hf0 k z fun x hx => hz x (hsub x hx)) hg0
      (fun k x hx z hz => by
        by_cases hzx : z ∈ T (c x) '' (univ ×ˢ Metric.closedBall (0 : ℂ) (2 * a))
        · exact hfZ k x hx z hzx
        refine hf0 k z fun x' hx' => hzx ?_
        obtain ⟨p, -, rfl⟩ := hz
        obtain ⟨p', hp', he⟩ := hx'
        obtain rfl : x' = x := injective_component h hT (T.injective he).1
        exact ⟨p', hp', he⟩)
      hgZ σ y u).trans (det_memberForm h hl σ hy u)
  let A : Fin 3 → (y : M.carrier) → 𝔼 [⋀^Fin 1]→L[ℝ] ℝ := fun p y =>
    Manifold.angularForm (𝓡 3) (leafWinding χ (l p)) y -
      Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) (g p)) y
  let θ : Fin 3 → M.carrier → 𝔼 →ₗ[ℝ] ℝ := fun p y =>
    ((ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼 ℝ (0 : Fin 1)).symm (A p y)).toLinearMap
  have hθ : ∀ p y (u : 𝔼), θ p y u = A p y ![u] := fun p y u =>
    congrArg (A p y) (funext fun i => by fin_cases i; rfl)
  have hsmooth : ∀ {F : M.carrier → ℝ} {y : M.carrier}, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ F y →
      ∀ (B : TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (u : TangentSpace (𝓡 3) y),
        (B - Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) F) y) ![u] =
          B ![u] - (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) F y u) := fun hF B u =>
    congrArg (B ![u] - ·) (Manifold.extDeriv_zeroForm_apply hF u)
  have hring : ∀ b c r w s : ℝ, b - c + s * (r - w) = b + s * r - c - s * w := fun _ _ _ _ _ => by
    ring
  have hring₀ : ∀ b c w : ℝ, b - c = b - c - 0 * w := fun _ _ _ => by ring
  refine ⟨f, g, θ, hfs, fun p y hy => hf0 p y (hK y hy _ (by linarith)),
    fun p x t w hw hwx u => ?_, hgs, fun p y hy => hg0 p y (hK y hy _ (by linarith)), hθ,
    fun p x t w hw u => ?_, fun y hy u => ?_, fun y hy hny σ u => ?_⟩
  · exact (hmove (fun y => Manifold.angularForm (𝓡 3) (nodeWinding χ v p) y -
      Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) (f p)) y) x t w (by linarith) u).trans
      (hfv p x t w hw hwx u)
  · exact (hθ p _ _).trans ((hmove (A p) x t w (by linarith) u).trans
      (hgv p x t w (by linarith) u))
  · refine Eq.trans ?_ ((hdet 0 y hy u).trans (by simp))
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.of_apply, hθ, A, memberForm, Pi.zero_apply, zero_mul, add_zero]
    exact (hsmooth (hgs i y hy) _ (u j)).trans (hring₀ _ _ _)
  · rw [← hdet σ y hy u]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.of_apply, hθ, A, memberForm]
    refine (congrArg₂ (fun z w => z + σ i * w) (hsmooth (hgs i y hy) _ (u j))
      (hsmooth (hfs i y (hny i)) _ (u j))).trans ?_
    exact hring _ _ _ _ _

end Manifold3.KKT.Node

end
