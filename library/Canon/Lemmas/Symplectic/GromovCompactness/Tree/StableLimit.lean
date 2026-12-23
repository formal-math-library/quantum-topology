/-
The stable Gromov limit of a smoothly convergent sequence of discs.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.LimitClass
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Corollaries

/-!
# Stable limits of convergent sequences

A sequence of Möbius transformations has a subsequence which converges, up to scalars, or
collapses the sphere less a point to a point.  In a Gromov limit the changes of parameters between
any two components collapse, so the parameters of at most one component converge along a
subsequence.  If the discs themselves converge smoothly on the closed disc, every other component
is constant.  So a stable limit consists of one disc, the limit of the discs up to an automorphism.

## Main results

* `Symplectic.GromovCompactness.exists_subseq_tendsto_or_collapsesTo`: subsequences of Möbius
  transformations.
* `JHolomorphic.IsGromovLimit.exists_eq_reparametrise`: the stable limit of a convergent sequence.
-/

open Filter Topology Set Metric Matrix JHolomorphic
open Canon.Models.RiemannSphereOnePoint (sphereInv)
open scoped Manifold ContDiff MatrixGroups

noncomputable section

universe u

namespace Symplectic.GromovCompactness

open OnePoint

/-- A Möbius transformation is given by a matrix of determinant one. -/
theorem exists_sl_smul_eq (g : GL (Fin 2) ℂ) :
    ∃ S : SL(2, ℂ), ∀ x : OnePoint ℂ, SpecialLinearGroup.toGL S • x = g • x := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g : Matrix (Fin 2) (Fin 2) ℂ).det two_pos
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact g.det_ne_zero (by simpa using hc.symm)
  have hdet : (c⁻¹ • (g : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
    rw [det_smul, ← hc, Fintype.card_fin, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc0)]
  have hent : ∀ i j, SpecialLinearGroup.toGL ⟨_, hdet⟩ i j = c⁻¹ * g i j := fun i j => rfl
  refine ⟨⟨_, hdet⟩, fun x => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite, hent, hc0, mul_div_mul_left]
  | coe z =>
    simp [gl_smul_coe_eq_ite, hent, hc0, mul_assoc, ← mul_add, mul_div_mul_left]

/-- A sequence of Möbius transformations has a subsequence which is given by convergent matrices
or collapses. -/
theorem exists_subseq_tendsto_or_collapsesTo (g : ℕ → GL (Fin 2) ℂ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ((∃ (h : ℕ → GL (Fin 2) ℂ) (G : GL (Fin 2) ℂ),
        (∀ n (x : OnePoint ℂ), h n • x = g (k n) • x) ∧ Tendsto h atTop (𝓝 G)) ∨
        ∃ b a, CollapsesTo (fun n => g (k n)) atTop b a) := by
  choose S hS using fun n => exists_sl_smul_eq (g n)
  by_cases h : Tendsto S atTop (cocompact SL(2, ℂ))
  · obtain ⟨k, hk, a, b, hab, -⟩ := Kleinian.Uniformisation.exists_collapsesTo h
    exact ⟨k, hk, Or.inr ⟨b, a, fun x hx => (hab x hx).congr fun q => hS _ _⟩⟩
  · obtain ⟨K, hK, hfr⟩ : ∃ K : Set SL(2, ℂ), IsCompact K ∧ ∃ᶠ n in atTop, S n ∈ K := by
      by_contra! hcon
      exact h (hasBasis_cocompact.tendsto_right_iff.2 hcon)
    have : FirstCountableTopology SL(2, ℂ) :=
      (Topology.IsInducing.subtypeVal (t := fun A : Fin 2 → Fin 2 → ℂ =>
        Matrix.det A = 1)).firstCountableTopology
    obtain ⟨G, -, k, hk, hG⟩ := hK.tendsto_subseq' hfr
    exact ⟨k, hk, Or.inl ⟨fun n => SpecialLinearGroup.toGL (S (k n)), SpecialLinearGroup.toGL G,
      fun n x => hS _ x, (SpecialLinearGroup.continuous_toGL.tendsto G).comp hG⟩⟩

/-- The composite of two collapses, the attracting point of the first not being the repelling one
of the second, is a collapse. -/
theorem CollapsesTo.mul {ι : Type*} {l : Filter ι} {g h : ι → GL (Fin 2) ℂ} {a b c d : OnePoint ℂ}
    (hg : CollapsesTo g l b a) (hh : CollapsesTo h l d c) (hcb : c ≠ b) :
    CollapsesTo (fun i => g i * h i) l d a := fun x hx =>
  ((hg c hcb).comp (tendsto_fst.prodMk (hh x hx))).congr fun _ => (mul_smul _ _ _).symm

/-- The images of a point other than the repelling one tend to the attracting one. -/
theorem CollapsesTo.tendsto_smul {ι : Type*} {l : Filter ι} {g : ι → GL (Fin 2) ℂ}
    {a b : OnePoint ℂ} (hg : CollapsesTo g l b a) {x : OnePoint ℂ} (hx : x ≠ b) :
    Tendsto (fun i => g i • x) l (𝓝 a) := by
  have h := (hg x hx).comp ((tendsto_id (x := l)).prodMk (tendsto_const_nhds (x := x)))
  exact h

/-- Convergent matrices do not collapse. -/
theorem CollapsesTo.not_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {g : ι → GL (Fin 2) ℂ}
    {G : GL (Fin 2) ℂ} {a b : OnePoint ℂ} (hg : CollapsesTo g l b a) : ¬ Tendsto g l (𝓝 G) := by
  intro h
  have key : ∀ x, x ≠ b → G • x = a := fun x hx =>
    tendsto_nhds_unique (((continuous_gl_smul_left x).tendsto G).comp h) (hg.tendsto_smul hx)
  have : Infinite (OnePoint ℂ) := Infinite.of_injective _ (coe_injective (X := ℂ))
  obtain ⟨x, hx, y, hy, hxy⟩ := (finite_singleton b).infinite_compl.nontrivial
  exact hxy (MulAction.injective G ((key x hx).trans (key y hy).symm))

variable {M : Type u} {T : NodalDisc M} {φ : Fin T.numDiscs ⊕ Fin T.numSpheres → ℕ → GL (Fin 2) ℂ}

/-- If the changes of parameters between neighbours collapse to the nodes, those along a path
collapse to the first node. -/
theorem exists_collapsesTo_of_isPath (hφ : ∀ α β, T.tree.Adj α β →
      CollapsesTo (fun n => (φ α n)⁻¹ * φ β n) atTop (T.node β α) (T.node α β)) :
    ∀ {α β : Fin T.numDiscs ⊕ Fin T.numSpheres} (p : T.tree.Walk α β), p.IsPath → ¬ p.Nil →
      ∃ b, CollapsesTo (fun n => (φ α n)⁻¹ * φ β n) atTop b (T.node α p.snd)
  | _, _, .nil, _, hn => absurd .nil hn
  | α, _, .cons (v := γ) h .nil, _, _ => ⟨T.node γ α, hφ α γ h⟩
  | α, β, .cons (v := γ) h (.cons (v := δ) h' q), hp, _ => by
    obtain ⟨hq, hα⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hp
    obtain ⟨b, hb⟩ := exists_collapsesTo_of_isPath hφ (.cons h' q) hq SimpleGraph.Walk.not_nil_cons
    refine ⟨b, ((hφ α γ h).mul hb fun he => hα ?_).congr (.of_forall fun n => ?_)⟩
    · rw [SimpleGraph.Walk.snd_cons] at he
      obtain rfl : δ = α := T.node_injOn γ h' h.symm he
      simp
    · simp [mul_assoc]

end Symplectic.GromovCompactness

namespace JHolomorphic

open Symplectic.GromovCompactness

/-- The closed disc in the sphere is closed. -/
theorem isClosed_closedDisc : IsClosed closedDisc :=
  ((isCompact_closedBall 0 1).image OnePoint.continuous_coe).isClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {u : ℕ → ℂ → M} {v : ℂ → M} {k : ℕ → ℕ}

/-- The values of smoothly convergent discs at a convergent sequence of points of the disc. -/
theorem tendsto_elim (hu : Manifold.TendstoSmoothlyOn I u v atTop (closedBall 0 1))
    (hk : Tendsto k atTop atTop) {y : ℕ → OnePoint ℂ} {a : OnePoint ℂ}
    (hy : Tendsto y atTop (𝓝 a)) (hmem : ∀ᶠ n in atTop, y n ∈ closedDisc) :
    a ∈ closedDisc ∧
      Tendsto (fun n => u (k n) ((y n).elim 0 id)) atTop (𝓝 (v (a.elim 0 id))) := by
  obtain ⟨p, hp, rfl⟩ := isClosed_closedDisc.mem_of_tendsto hy hmem
  refine ⟨⟨p, hp, rfl⟩,
    (hu.tendsto_prod hp).comp (hk.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))⟩
  · have h : ContinuousAt (fun x : OnePoint ℂ => x.elim 0 id) p := by
      rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff]
      exact continuousAt_id
    exact h.tendsto.comp hy
  · filter_upwards [hmem] with n ⟨q, hq, he⟩
    rw [← he]
    exact hq

/-- A map of the closed disc which is constant off finitely many points is constant. -/
theorem eqOn_closedBall_of_finite [T2Space M] {f : ℂ → M} (hf : ContinuousOn f (closedBall 0 1))
    {F : Set ℂ} (hF : F.Finite) {p : M} (h : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ F → f z = p) :
    ∀ z ∈ closedBall (0 : ℂ) 1, f z = p := by
  have hcl : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1 \ F) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact closure_minimal ((dense_univ.sdiff_finite hF).open_subset_closure_inter isOpen_ball
      |>.trans (closure_mono fun z hz => ⟨hz.1, hz.2.2⟩)) isClosed_closure
  exact EqOn.of_subset_closure (fun z hz => h z (ball_subset_closedBall hz.1) hz.2) hf
    continuousOn_const (sdiff_subset.trans ball_subset_closedBall) hcl

/-- A limit of automorphisms of the disc is one. -/
theorem isDiscAutomorphism_of_tendsto {h : ℕ → GL (Fin 2) ℂ} {G : GL (Fin 2) ℂ}
    (hG : Tendsto h atTop (𝓝 G)) (hh : ∀ n, IsDiscAutomorphism (h n)) : IsDiscAutomorphism G := by
  have key : ∀ {h : ℕ → GL (Fin 2) ℂ} {G : GL (Fin 2) ℂ}, Tendsto h atTop (𝓝 G) →
      (∀ n, IsDiscAutomorphism (h n)) → ∀ x ∈ closedDisc, G • x ∈ closedDisc :=
    fun hG hh x hx => isClosed_closedDisc.mem_of_tendsto
      (((OnePoint.continuous_gl_smul_left x).tendsto _).comp hG)
      (.of_forall fun n => (isDiscAutomorphism_iff.1 (hh n) x).2 hx)
  refine isDiscAutomorphism_iff.2 fun x => ⟨fun hx => ?_, key hG hh x⟩
  simpa using key hG.inv (fun n => isDiscAutomorphism_inv (hh n)) _ hx

variable [IsManifold I ∞ M] {σ : SymplecticForm I M} {T : NodalDisc M}

/-- **The stable limit of a convergent sequence is unique**: if discs converge smoothly on the
closed disc, a stable holomorphic nodal disc to which they converge in Gromov's sense is a single
disc, their limit composed with an automorphism of the disc. -/
theorem IsGromovLimit.exists_eq_reparametrise [T2Space M] (h : IsGromovLimit σ u T)
    (hT : T.IsStable) {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {L : Set M}
    (hJ : T.IsHolomorphic J L) (hu : Manifold.TendstoSmoothlyOn I u v atTop (closedBall 0 1)) :
    ∃ a, (∀ β : Fin T.numDiscs ⊕ Fin T.numSpheres, β = Sum.inl a) ∧
      ∃ g, IsDiscAutomorphism g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, T.disc a z = reparametrise v g z := by
  obtain ⟨φ, hauto, hdisc, hmem, hsphere, -, hnode, -⟩ := h
  have hfin : ∀ α, (T.nodes α).Finite := fun α => (toFinite (T.tree.neighborSet α)).image _
  have hcoe : ∀ F : Set (OnePoint ℂ), F.Finite → {z : ℂ | (z : OnePoint ℂ) ∈ F}.Finite :=
    fun F hF => hF.preimage OnePoint.coe_injective.injOn
  have hpure : ∀ (S : Set ℂ) {z : ℂ}, z ∈ S → Tendsto (fun _ : ℕ => z) atTop (𝓝[S] z) :=
    fun S z hz => tendsto_const_pure.mono_right (pure_le_nhdsWithin hz)
  -- the values of the components along a subsequence
  have hvalD : ∀ i, ∀ {k : ℕ → ℕ}, StrictMono k → ∀ {z : ℂ} {a : OnePoint ℂ},
      z ∈ closedBall (0 : ℂ) 1 → (z : OnePoint ℂ) ∉ T.nodes (Sum.inl i) →
      Tendsto (fun n => φ (Sum.inl i) (k n) • (z : OnePoint ℂ)) atTop (𝓝 a) →
      a ∈ closedDisc ∧ T.disc i z = v (a.elim 0 id) := fun i k hk z a hz hz' ha => by
    obtain ⟨h1, h2⟩ := tendsto_elim hu hk.tendsto_atTop ha (.of_forall fun n =>
      (isDiscAutomorphism_iff.1 (hauto i (k n)) _).2 ⟨z, hz, rfl⟩)
    have h3 := ((hdisc i).tendsto_prod ⟨hz, hz'⟩).comp
      (hk.tendsto_atTop.prodMk (hpure _ ⟨hz, hz'⟩))
    exact ⟨h1, tendsto_nhds_unique h3 h2⟩
  have hvalS : ∀ j, ∀ {k : ℕ → ℕ}, StrictMono k → ∀ {z : ℂ} {a : OnePoint ℂ},
      (z : OnePoint ℂ) ∉ T.nodes (Sum.inr j) →
      Tendsto (fun n => φ (Sum.inr j) (k n) • (z : OnePoint ℂ)) atTop (𝓝 a) →
      a ∈ closedDisc ∧ T.sphere j z = v (a.elim 0 id) := fun j k hk z a hz ha => by
    obtain ⟨h1, h2⟩ := tendsto_elim hu hk.tendsto_atTop ha
      ((hk.tendsto_atTop.prodMk (tendsto_const_nhds (x := (z : OnePoint ℂ)))).eventually
        (hmem j z hz))
    have h3 := ((hsphere j).tendsto_prod hz).comp
      (hk.tendsto_atTop.prodMk (hpure _ hz))
    exact ⟨h1, tendsto_nhds_unique h3 h2⟩
  -- a component whose parameters collapse along a subsequence is constant
  have hghost : ∀ α, ∀ {k : ℕ → ℕ}, StrictMono k → ∀ {b a : OnePoint ℂ},
      CollapsesTo (fun n => φ α (k n)) atTop b a → T.IsConstant α := by
    rintro (i | j) k hk b a hc
    · refine ⟨v (a.elim 0 id), eqOn_closedBall_of_finite (hJ.1 i).1.1.continuousOn
        (hcoe _ ((hfin (Sum.inl i)).insert b)) fun z hz hz' => ?_⟩
      exact (hvalD i hk hz (fun h => hz' (Or.inr h)) (hc.tendsto_smul fun h => hz' (Or.inl h))).2
    · refine ⟨v (a.elim 0 id), congrFun ((RootedData.continuous_of_isSphere (hJ.2 j)).ext_on
        (dense_univ.sdiff_finite (((hfin (Sum.inr j)).insert b).insert OnePoint.infty))
        continuous_const fun x hx => ?_)⟩
      induction x using OnePoint.rec with
      | infty => exact absurd (Or.inl rfl) hx.2
      | coe z => exact (hvalS j hk (fun h => hx.2 (Or.inr (Or.inr h)))
          (hc.tendsto_smul fun h => hx.2 (Or.inr (Or.inl h)))).2
  have hconst : ∀ j, T.IsConstant (Sum.inr j) := fun j => by
    obtain ⟨k, hk, ⟨h, G, hh, hG⟩ | ⟨b, a, hc⟩⟩ :=
      exists_subseq_tendsto_or_collapsesTo (φ (Sum.inr j))
    · have hinf : {x | G • x ∉ closedDisc}.Infinite := infinite_of_mem_nhds (G⁻¹ • OnePoint.infty)
        ((isClosed_closedDisc.isOpen_compl.preimage (OnePoint.continuous_gl_smul G)).mem_nhds
          (by simp [infty_notMem_closedDisc]))
      refine absurd (((hfin (Sum.inr j)).insert OnePoint.infty).subset fun x hx => ?_) hinf
      induction x using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe z =>
        refine Or.inr (by_contra fun hz => hx (hvalS j hk hz ?_).1)
        exact (((OnePoint.continuous_gl_smul_left (z : OnePoint ℂ)).tendsto G).comp hG).congr
          fun n => hh n z
    · exact hghost _ hk hc
  have huniq : ∀ α β, ¬ T.IsConstant α → ¬ T.IsConstant β → α = β := fun α β hα hβ => by
    by_contra hne
    obtain ⟨p, hp⟩ := (T.isTree.connected.preconnected α β).exists_isPath
    obtain ⟨b, hb⟩ := exists_collapsesTo_of_isPath hnode p hp (SimpleGraph.Walk.not_nil_of_ne hne)
    obtain ⟨k, hk, ⟨h, G, hh, hG⟩ | ⟨_, _, hc⟩⟩ := exists_subseq_tendsto_or_collapsesTo (φ α)
    · obtain ⟨k', hk', ⟨h', G', hh', hG'⟩ | ⟨_, _, hc⟩⟩ :=
        exists_subseq_tendsto_or_collapsesTo fun n => φ β (k n)
      · have hcol : CollapsesTo (fun n => (h (k' n))⁻¹ * h' n) atTop b (T.node α p.snd) :=
          fun x hx => ((hb.comp (hk.comp hk').tendsto_atTop) x hx).congr fun q => by
            simp only [mul_smul, hh', Function.comp_apply]
            rw [inv_smul_eq_iff, ← hh, smul_inv_smul]
        exact hcol.not_tendsto ((hG.comp hk'.tendsto_atTop).inv.mul hG')
      · exact hβ (hghost β (hk.comp hk') hc)
    · exact hα (hghost α hk hc)
  obtain ⟨α, hα⟩ : ∃ α, ¬ T.IsConstant α := by
    by_contra! hcon
    exact T.not_isStable_of_forall_isConstant hcon hT
  rcases α with a | j
  · have hone := T.eq_inl_of_isStable hT fun α => ⟨fun h => huniq _ _ h hα, fun h => h ▸ hα⟩
    refine ⟨a, hone, ?_⟩
    obtain ⟨k, hk, ⟨h, G, hh, hG⟩ | ⟨b, c, hc⟩⟩ :=
      exists_subseq_tendsto_or_collapsesTo (φ (Sum.inl a))
    · refine ⟨G, isDiscAutomorphism_of_tendsto hG fun n => ?_, fun z hz => ?_⟩
      · exact isDiscAutomorphism_iff.2 fun x => by rw [hh, isDiscAutomorphism_iff.1 (hauto a _)]
      · have hn : T.nodes (Sum.inl a) = ∅ := T.nodes_eq_empty hone
        exact (hvalD a hk hz (by simp [hn]) ((((OnePoint.continuous_gl_smul_left
          (z : OnePoint ℂ)).tendsto G).comp hG).congr fun n => hh n z)).2
    · exact absurd (hghost _ hk hc) hα
  · exact absurd (hconst j) hα

end JHolomorphic
