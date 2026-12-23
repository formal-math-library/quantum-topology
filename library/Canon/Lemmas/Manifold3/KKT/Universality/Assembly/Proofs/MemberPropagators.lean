/-
Propagators of the manifolds of an alternating sum of Y-graphs from one of the manifold.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.MemberSplice
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.MemberData
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeBlend
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TurnedForm
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.OuterForm

/-!
# The propagators of the members

A split propagator of the manifold gives propagators of the turned framings of all results of
surgeries along subfamilies of the Y-graphs, carried into each other by the identifications of the
pieces, with the normal form at pairs of points of two members changed by the node forms.

## Main results

* `Manifold3.KKT.exists_memberPropagators`.
-/

open Set Function Filter Clasper
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold Node

private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev I₂ : ModelWithCorners ℝ (𝔼 × 𝔼) (ModelProd 𝔼 𝔼) := (𝓡 3).prod (𝓡 3)

/-- The changed form with coefficients vanishing outside a subfamily is that of the subfamily. -/
theorem changedForm_changedSign {M : Type*} [TopologicalSpace M] [ChartedSpace 𝔼 M] {k : ℕ}
    (η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (σ : Fin k × Fin 3 → ℝ)
    (K : Fin k × Fin 3 → Fin k × Fin 3 → ℝ)
    (φ ψ : Fin k × Fin 3 → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (s : Finset (Fin k)) :
    changedForm η (changedSign σ s) K φ ψ =
      changedForm η (fun c : s × Fin 3 => σ (c.1, c.2))
        (fun c d : s × Fin 3 => K (c.1, c.2) (d.1, d.2))
        (fun c : s × Fin 3 => φ (c.1, c.2)) (fun c : s × Fin 3 => ψ (c.1, c.2)) := by
  funext p
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [changedForm_apply, changedForm_apply]
  set e : s × Fin 3 → Fin k × Fin 3 := fun c => (c.1, c.2)
  have he : Function.Injective e := fun c d h => by
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  have hin : ∀ c, changedSign σ s (e c) = σ (e c) := fun c => if_pos c.1.2
  have hout : ∀ b ∉ range e, changedSign σ s b = 0 := fun b hb =>
    if_neg fun h => hb ⟨(⟨b.1, h⟩, b.2), rfl⟩
  have hsum : ∀ g : Fin k × Fin 3 → ℝ, (∀ b ∉ range e, g b = 0) → ∑ b, g b = ∑ c, g (e c) :=
    fun g hg => (Fintype.sum_of_injective e he (fun c => g (e c)) g hg fun _ => rfl).symm
  rw [hsum _ fun b hb => by rw [hout b hb, zero_mul],
    hsum _ fun b hb => Finset.sum_eq_zero fun _ _ => by simp only [hout b hb, zero_mul]]
  simp only [hin]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hsum _ fun b hb => by simp only [hout b hb, mul_zero, zero_mul]]
  simp only [hin]
  rfl

variable {M : BordismB.ClosedOrientedManifold 3} {k : ℕ}
  {S : Fin k → GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U O : Fin k → Set M.carrier}
  {e : 𝔼 → M.carrier} {r : ℝ} {τ : (p : M.carrier) → 𝔼 ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The propagators of the members.** -/
theorem exists_memberPropagators
    (hrat : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (hOU : ∀ i, O i ⊆ U i)
    (P : GluedFamily κ O) (D : MemberTurns κ U τ) (hD : D.support = P.support)
    {ends : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes × Fin 3 ≃
      Fin (S i).numEdges × Bool}
    {twist : ∀ i, Fin (S i).numEdges → Bool}
    {χ : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes →
      ℝ × ℂ → M.carrier}
    (hχ : ∀ i, IsAtlas M.orientation ∅ (S i).leaf (S i).diskLeaf (S i).node (S i).edge (ends i)
      (twist i) (χ i))
    (hUχ : ∀ i, U i = ⋃ c, χ i c '' chartDomain c)
    (hκ : ∀ i x t (w : ℂ), ‖w‖ ≤ 1 →
      κ i (ends i x) (t, w) = χ i (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (hPK : ∀ i, P.support i = atlasSupport (χ i)) (hY : ∀ i, (S i).IsYGraph)
    {v : ∀ i, Fin (S i).numNodes} {l : ∀ i, Fin 3 → Fin (S i).numLeaves}
    (hl : ∀ i p, (ends i (Sum.inl (l i p))).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1)
    (heU : ∀ i, e 0 ∉ U i)
    (heK : ∀ i w, e w ∉ P.support i)
    (hframe : ∀ s, IsStandardAtInfinity (P.manifold s).orientation ((P.gluing s).map ∘ e) r
      (D.framing (P.gluing s)))
    {S₀ β : (p : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {G : M.carrier × M.carrier → 𝔼} {N : Set (M.carrier × M.carrier)}
    (h : SplitPropagator M.orientation e r τ S₀ β G N)
    {a : ℝ} (ha : 0 < a) (f : Fin k → Fin 3 → M.carrier → ℝ)
    (hf : ∀ i p, ∀ y ∈ (nodeCore (χ i) (v i) p)ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (f i p) y)
    (hf0 : ∀ i p y, y ∉ P.support i → f i p y = 0)
    (φ : Fin k → Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hφ : ∀ i p x, φ i p x = angularForm (𝓡 3) (nodeWinding (χ i) (v i) p) x -
      extDeriv (𝓡 3) (zeroForm (𝓡 3) (f i p)) x)
    (hφval : ∀ i p x t (w : ℂ), ‖w‖ < a → (w ≠ 0 ∨ x ≠ Sum.inr (Sum.inr (v i, p))) → ∀ u : ℝ × ℂ,
      φ i p (κ i (ends i x) (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ i (ends i x)) (t, w) u] =
        (if x = Sum.inr (Sum.inr (v i, p)) then 1 else 0) / (2 * Real.pi) * (u.2 / w).im +
          (if x ≠ Sum.inr (Sum.inr (v i, p)) ∧
              (ends i x).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1 then
            (if twist i (ends i x).1 then 1 else -1) else 0) / (2 * Real.pi) * u.1) :
    ∃ η : ∀ s, (q : (P.manifold s).carrier × (P.manifold s).carrier) →
        TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ s, IsPropagator (P.manifold s).orientation ((P.gluing s).map ∘ e) r
        (D.framing (P.gluing s)) (η s)) ∧
      (∀ s t o o' h h', ∀ x ∈ P.piece s o, ∀ y ∈ P.piece s o', x ≠ y → ∀ A B : 𝔼 × 𝔼,
        η t (P.change s t o h x, P.change s t o' h' y)
          ![(mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) x A.1,
              mfderiv (𝓡 3) (𝓡 3) (P.change s t o' h') y A.2),
            (mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) x B.1,
              mfderiv (𝓡 3) (𝓡 3) (P.change s t o' h') y B.2)] =
          η s (x, y) ![A, B]) ∧
      ∀ (c : Fin k → Fin 3 → Fin k → Fin 3 → ℝ)
        (θ : Fin k → Fin 3 → M.carrier → 𝔼 →ₗ[ℝ] ℝ),
        (∀ i p x t (w : ℂ), ‖w‖ ≤ 2 * a → ∀ u : ℝ × ℂ,
          θ i p (κ i (ends i x) (t, w)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ i (ends i x)) (t, w) u) =
            (if x = Sum.inl (l i p) then 1 else 0) / (2 * Real.pi) * u.1) →
        (∀ i j, i ≠ j → ∀ x ∈ O i, ∀ y ∈ O j, ∀ A B : 𝔼 × 𝔼, (S₀ + β) (x, y) ![A, B] =
          ∑ p, ∑ q, c i p j q * (θ i p x A.1 * θ j q y B.2 - θ i p x B.1 * θ j q y A.2)) →
        (∀ i j, i ≠ j → ∀ p, ∀ g : M.carrier → ℝ, g (e 0) = 0 →
          (∀ y ∈ (nodeCore (χ i) (v i) p)ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) →
          (∀ y ∈ (nodeCore (χ i) (v i) p)ᶜ, y ≠ e 0 → extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y =
            coreForm (S₀ + β) (fun t => κ i (ends i (Sum.inr (Sum.inr (v i, p)))) (t, 0)) y -
              φ i p y) → ∀ y ∈ O j, g y = 0) →
        ∀ s i j, i ≠ j → ∀ x ∈ O i, x ∉ coresOn (memberTubes κ) (memberSet S s) →
          ∀ y ∈ O j, y ∉ coresOn (memberTubes κ) (memberSet S s) → ∀ A B : 𝔼 × 𝔼,
          η s ((P.gluing s).map x, (P.gluing s).map y)
            ![(mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map x A.1,
                mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map y A.2),
              (mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map x B.1,
                mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map y B.2)] =
          ∑ p, ∑ q, c i p j q *
            ((θ i p x A.1 - (if i ∈ s then
                (if twist i (ends i (Sum.inl (l i p))).1 then 1 else -1) * φ i p x ![A.1] else 0)) *
              (θ j q y B.2 - (if j ∈ s then
                (if twist j (ends j (Sum.inl (l j q))).1 then 1 else -1) * φ j q y ![B.2] else 0)) -
            (θ i p x B.1 - (if i ∈ s then
                (if twist i (ends i (Sum.inl (l i p))).1 then 1 else -1) * φ i p x ![B.1] else 0)) *
              (θ j q y A.2 - (if j ∈ s then
                (if twist j (ends j (Sum.inl (l j q))).1 then 1 else -1) * φ j q y ![A.2] else 0)))
    := by
  classical
  have hS : ∀ i, (S i).IsSurgeryTube (U i) (κ i) := fun i =>
    ⟨ends i, twist i, χ i, hχ i, hUχ i, hκ i⟩
  have he0 : ∀ i, e 0 ∉ O i := fun i hi => heU i (hOU i hi)
  -- a radius small enough for the blend
  obtain ⟨a', ha'0, ha'a, ha'12⟩ : ∃ a' : ℝ, 0 < a' ∧ a' ≤ a ∧ a' ≤ 1 / 12 :=
    ⟨min a (1 / 12), lt_min ha (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨β', ψ, K, hsp, hKs, hψ, hφ0, hφs, hnf, hform⟩ :=
    exists_memberData hrat hU hOU P hχ hUχ hκ hPK hY hl heU heK h ha'0 (by linarith) f hf hf0 hφ
      fun i p x t w hw => hφval i p x t w (hw.trans_le ha'a)
  choose mφ lφ mψ lψ γ b hnf using hnf
  have hρ0 : 0 < a' / 2 := by positivity
  have hρ4 : a' / 2 ≤ 1 / 4 := by linarith
  have hnodeI : ∀ (b : Fin k × Fin 3) (s : Finset (Fin k)), b.1 ∈ s →
      coresOn (memberTubes κ) {nodeComponent ends v b} ⊆ coresOn (memberTubes κ) (memberSet S s) :=
    fun b s hb => coresOn_mono (singleton_subset_iff.2 (mem_memberSet.2 hb))
  have hleafI : ∀ (b : Fin k × Fin 3) (s : Finset (Fin k)), b.1 ∈ s →
      coresOn (memberTubes κ) {leafComponent ends l b} ⊆ coresOn (memberTubes κ) (memberSet S s) :=
    fun b s hb => coresOn_mono (singleton_subset_iff.2 (mem_memberSet.2 hb))
  obtain ⟨α, H, hα, hαd, hαtube, hαpair, hαloc, hHloc, hH, hHend, hHd, hHdec⟩ :=
    exists_turnedForms hS hU P D hD heK hsp hρ0 (by linarith) (σ := memberSign twist ends l) (φ := fun c => φ c.1 c.2)
      (ψ := ψ) hKs
      (fun b y hy => hφ0 b.1 b.2 y hy)
      (fun b y hy => hφs b.1 b.2 y fun hc => hy (hnodeI b {b.1} (Finset.mem_singleton_self _) hc))
      (fun b y hy => hψ b y fun hc => hy (hleafI b {b.1} (Finset.mem_singleton_self _) hc))
  -- the outer forms
  have htube : ∀ (c : memberCores S) (θ : ℝ) (z : ℂ), ‖z‖ ≤ 1 → ∀ w, memberTubes κ c (θ, z) ≠ e w :=
    fun c θ z hz w hw => heK c.1 w (hw ▸ P.tube_mem c θ z hz)
  have hW2 := fun s => (P.gluing s).exists_outerForm (Set.toFinite _) (hframe s)
    (fun c _ => htube c) hsp (by linarith : 2 * (a' / 2) ≤ 1) (hnf s)
    (fun c y hy => (hφs c.1 c.2 y fun hc => hy (hnodeI (c.1, c.2) s c.1.2 hc)).1 y rfl)
    (fun c y hy => (hψ (c.1, c.2) y fun hc => hy (hleafI (c.1, c.2) s c.1.2 hc)).1 y rfl)
    (hα s) (hαd s)
    (fun c hc θ z hz hzr y hy => by
      rw [hαtube s c hc θ z hz hzr y hy, changedForm_changedSign])
    (hH s) (hHend s) (hHdec s) (hHd s)
  choose θ hθ hθd hθs hθe hDend hDd hDdec using hW2
  have hDirs := fun s => (P.gluing s).pushDirection_swap e r (H s) (hH s)
  -- the forms of the single members
  have hW1 := fun i => (P.gluing {i}).exists_tubeBlend (Set.toFinite _) (p := e 0)
    (σ := D.framing (P.gluing {i})) (hframe {i}).2.2.2.1
    (fun c hc t w hw => P.tube_ne_map (fun j => heK j 0) hc t hw)
    (by linarith) (hθ {i}) (hθd {i}) (hθs {i}) (hDirs {i})
    (fun x hx => by
      obtain ⟨W, βW, hW, hxW, hβW, hsm, hval, -, -, hd⟩ := hDdec {i} (x, x) (Or.inl rfl)
        fun _ c hc hxc => by
          obtain ⟨⟨t, w⟩, hw, hq⟩ := hxc
          exact hx c hc t w (lt_of_le_of_lt hw (by linarith)) hq
      exact ⟨W, βW, hW, hxW, hβW, hsm, fun z hz hzs => (hval z hz ⟨hzs.1, hzs.2.1, hzs.2.2.1⟩).2, hd⟩)
    fun x hx0 hx u => P.mfderiv_diag_of_far D hU (hDd {i}) hx0 hx u
  choose ν D₁ hν hνd hνs hνoff hD₁s hD₁d hνloc using hW1
  -- the blend of a member in every subfamily
  have hW4 := fun s i (hi : i ∈ s) => P.memberBlend_spec D hD hU he0 hi (θ := θ)
    (Dir := fun s => (P.gluing s).pushDirection e r (H s))
    (P.extension_change_singleton he0 hρ4 hαloc hθ hθe hi)
    (fun x hx y hy => P.pushDirection_change (fun t => (hframe t).1) heK hHloc
      (GluedFamily.sameState_singleton hi) (GluedFamily.sameState_singleton hi) hx hy)
    (hν i) (hνd i) (hνs i) (hνoff i) (hD₁s i) (hD₁d i) (hνloc i)
  choose hQsm hQd hQs hQθ hQDir hQswap hQframe hQloc using hW4
  -- the propagators
  have hspl := fun s => P.exists_splice (hframe s) he0 heK hρ4 (hθ s) (hθd s) (hθs s) (hDirs s)
    (hDend s)
    (fun x hx hxP u => P.mfderiv_diag_of_far D hU (hDd s) hx (P.tube_ne_of_notMem_piece hxP) u)
    (hDdec s) (ν := fun i : s => pullback I₂ I₂
      (Prod.map (P.change s {i.1} (some i.1) (GluedFamily.sameState_singleton i.2))
        (P.change s {i.1} (some i.1) (GluedFamily.sameState_singleton i.2))) (ν i.1))
    (D' := fun i : s => D₁ i.1 ∘
      Prod.map (P.change s {i.1} (some i.1) (GluedFamily.sameState_singleton i.2))
        (P.change s {i.1} (some i.1) (GluedFamily.sameState_singleton i.2)))
    (fun i => hQsm s i.1 i.2) (fun i => hQd s i.1 i.2) (fun i => hQs s i.1 i.2)
    (fun i => hQθ s i.1 i.2) (fun i => hQDir s i.1 i.2) (fun i => hQswap s i.1 i.2)
    (fun i => hQframe s i.1 i.2) (fun i => hQloc s i.1 i.2)
  choose η hη hηi hηθ hη0 using hspl
  refine ⟨η, hη, P.form_change_of_splice he0 hρ4 hαloc hθ hθe hηi hηθ hη0, ?_⟩
  -- the normal form at two members
  intro c ϑ hϑ hpair hg s i j hij x hx hxc y hy hyc A B
  refine (P.form_map_map he0 hρ4 (hθe s) (hηθ s) hij hx hxc hy hyc A B).trans ?_
  rw [hαpair s i j hij x hx y hy]
  refine (hform c ϑ (fun i p x t w hw => hϑ i p x t w (hw.trans (by linarith))) hpair hg i j hij
    x hx y hy (changedSign (memberSign twist ends l) s) A B).trans ?_
  simp only [changedSign, memberSign, ite_mul, zero_mul]

end Manifold3.KKT

end
