/-
Loop group spaces over Banach manifolds whose components have different model spaces.
-/
import Canon.Lemmas.StatementNotions.LoopGroup.Carrier
import Canon.Lemmas.StatementNotions.LoopGroup.ProperSum
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The pieces of a loop group space of several models

The points of a Banach manifold near which it is modelled on one given Banach space form an open
set.  A group of diffeomorphisms preserves these sets.  For a Hamiltonian loop group space with
proper moment map finitely many of them are nonempty, so they are the pieces of a loop group space
of several models.

## Main results

* `StatementNotions.LoopGroup.smul_mem_of_model`: the pieces are invariant.
* `StatementNotions.LoopGroup.exists_loopManifold_of_pieces`: any number of pieces will do.
-/

noncomputable section

open Set Function LieGroup Topology Filter
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

universe v w

namespace StatementNotions.LoopGroup

/-- **The parts of a manifold with different models are invariant.** Let `X` be covered by open
subsets `U k` that are manifolds modelled on Banach spaces `P k`, no two of which are isomorphic.
If the elements of a group act on `X` by differentiable maps, then they preserve each `U k`. -/
theorem smul_mem_of_model {Γ X K : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    (U : K → Opens X) (hU : ∀ x, ∃ k, x ∈ U k) (P : K → Type*) [∀ k, NormedAddCommGroup (P k)]
    [∀ k, NormedSpace ℝ (P k)] [∀ k, ChartedSpace (P k) (U k)]
    (hP : ∀ k l, Nonempty (P k ≃L[ℝ] P l) → k = l)
    (hd : ∀ (γ : Γ) (k l : K) (x : U k), γ • (x : X) ∈ U l → ∃ f : U k → U l,
      (∀ᶠ z in 𝓝 x, (f z : X) = γ • (z : X)) ∧ MDifferentiableAt 𝓘(ℝ, P k) 𝓘(ℝ, P l) f x)
    (γ : Γ) {k : K} {x : X} (hx : x ∈ U k) : γ • x ∈ U k := by
  obtain ⟨l, hl⟩ := hU (γ • x)
  obtain ⟨f, hf, hfd⟩ := hd γ k l ⟨x, hx⟩ hl
  obtain ⟨g, hg, hgd⟩ := hd γ⁻¹ l k ⟨γ • x, hl⟩ (by simpa using hx)
  have hfx : f ⟨x, hx⟩ = ⟨γ • x, hl⟩ := Subtype.ext hf.self_of_nhds
  have hgx : g ⟨γ • x, hl⟩ = ⟨x, hx⟩ := Subtype.ext (by simpa using hg.self_of_nhds)
  have hgf : g ∘ f =ᶠ[𝓝 ⟨x, hx⟩] id := by
    have h := hfd.continuousAt.eventually (hfx ▸ hg)
    filter_upwards [hf, h] with z h1 h2
    exact Subtype.ext (by simp [h2, h1])
  have hfg : f ∘ g =ᶠ[𝓝 ⟨γ • x, hl⟩] id := by
    have h := hgd.continuousAt.eventually (hgx ▸ hf)
    filter_upwards [hg, h] with z h1 h2
    exact Subtype.ext (by simp [h2, h1])
  let A (z : U k) : P k →L[ℝ] P l := mfderiv 𝓘(ℝ, P k) 𝓘(ℝ, P l) f z
  let B (w : U l) : P l →L[ℝ] P k := mfderiv 𝓘(ℝ, P l) 𝓘(ℝ, P k) g w
  have hBA : (B (f ⟨x, hx⟩)).comp (A ⟨x, hx⟩) = ContinuousLinearMap.id ℝ (P k) :=
    (mfderiv_comp _ (hfx ▸ hgd) hfd).symm.trans (hgf.mfderiv_eq.trans mfderiv_id)
  have hAB : (A (g ⟨γ • x, hl⟩)).comp (B ⟨γ • x, hl⟩) = ContinuousLinearMap.id ℝ (P l) :=
    (mfderiv_comp _ (hgx ▸ hfd) hgd).symm.trans (hfg.mfderiv_eq.trans mfderiv_id)
  rw [hfx] at hBA
  rw [hgx] at hAB
  obtain rfl := hP k l ⟨ContinuousLinearEquiv.equivOfInverse (A ⟨x, hx⟩) (B ⟨γ • x, hl⟩)
    (fun v => DFunLike.congr_fun hBA v) fun v => DFunLike.congr_fun hAB v⟩
  exact hl

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}
  {X : Type w} [TopologicalSpace X] [MulAction (SobolevLoop E G s) X] {Ψ : X → LoopConnection E s}
  {K : Type*} (N : K → HamiltonianLoopSpace.{v} m s) (j : ∀ k, (N k).carrier → X)
  (hj : ∀ k, IsOpenEmbedding (j k))
  (hsmul : ∀ k (γ : SobolevLoop E G s) (x : (N k).carrier), j k (γ • x) = γ • j k x)
  (hm : ∀ k x, Ψ (j k x) = (N k).momentMap x)
  (hdisj : Pairwise (Function.onFun Disjoint fun k => range (j k)))
  (hcover : ⋃ k, range (j k) = univ)

include hj hsmul hm hdisj hcover

/-- A space with a proper map to the connections has only finitely many nonempty pieces. -/
theorem finite_nonempty_piece [ConnectedSpace G] (hΨ : IsProperMap Ψ) :
    {k | Nonempty (N k).carrier}.Finite := by
  have hx : ∀ x, ∃ k y, j k y = x := fun x =>
    mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ k, range (j k))
  have heq : ∀ (γ : SobolevLoop E G s) x, Ψ (γ • x) = γ.gaugeAction (Ψ x) := fun γ x => by
    obtain ⟨k, y, rfl⟩ := hx x
    rw [← hsmul, hm, hm, (N k).isHamiltonian.momentMap_smul]
  have hu := (compactSpace_holonomyQuotient hΨ heq).isCompact_univ
  let W (k : K) : Set (HolonomyQuotient E G s X) := Quotient.mk _ '' range (j k)
  have hW : ∀ k, (Quotient.mk _ : X → HolonomyQuotient E G s X) ⁻¹' W k = range (j k) := fun k => by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro x ⟨_, ⟨y, rfl⟩, h⟩
    obtain ⟨γ, hγ⟩ := Quotient.exact h
    exact ⟨(γ⁻¹ : SobolevLoop E G s) • y, by rw [hsmul, ← hγ]; exact inv_smul_smul _ x⟩
  obtain ⟨t, ht⟩ := hu.elim_finite_subcover W
    (fun k => isQuotientMap_quot_mk.isOpen_preimage.1 (hW k ▸ (hj k).isOpen_range)) fun p _ => by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
      obtain ⟨k, hk⟩ := hx x
      exact mem_iUnion.2 ⟨k, x, hk, rfl⟩
  refine t.finite_toSet.subset fun k ⟨y⟩ => ?_
  obtain ⟨l, hl, hy⟩ := mem_iUnion₂.1 (ht (mem_univ (Quotient.mk _ (j k y))))
  suffices k = l from this ▸ hl
  by_contra hkl
  exact Set.disjoint_left.1 (hdisj hkl) ⟨y, rfl⟩ ((hW l).subset hy)

/-- **Any pieces will do.** Let a space `X` with an action of the loops and a proper map to the
connections be covered by disjoint open copies of Hamiltonian loop group spaces `N k`, in any number
and with any model spaces.  Then `X` is the space of a loop group space of several models, whose
nonempty pieces are the `N k`. -/
theorem exists_loopManifold_of_pieces [ConnectedSpace G] [Nonempty K] (hΨ : IsProperMap Ψ) :
    ∃ (M : HamiltonianLoopManifold.{v} m s) (e : M.carrier ≃ₜ X),
      (∀ (γ : SobolevLoop E G s) (x : M.carrier), e (γ • x) = γ • e x) ∧
        (∀ x, Ψ (e x) = M.momentMap x) ∧
        ∀ k, Nonempty (N k).carrier → ∃ (i : ℕ) (f : (N k).carrier
            ≃ₘ⟮𝓘(ℝ, (N k).Model), 𝓘(ℝ, (M.part i).Model)⟯ (M.part i).carrier),
          Manifold.pullback 𝓘(ℝ, (N k).Model) 𝓘(ℝ, (M.part i).Model) f (M.part i).form =
            (N k).form ∧ ∀ x, e ⟨i, f x⟩ = j k x := by
  classical
  have := (finite_nonempty_piece N j hj hsmul hm hdisj hcover hΨ).to_subtype
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat {k | Nonempty (N k).carrier}
  -- the piece in place `i`
  let c (i : ℕ) : K := if h : i ∈ range n then h.choose else Classical.arbitrary K
  have hc : ∀ k, c (n k) = k := fun k => by
    have h : n k ∈ range n := ⟨k, rfl⟩
    simp only [c, dif_pos h]
    exact congrArg Subtype.val (hn h.choose_spec)
  let V (i : ℕ) : Opens (N (c i)).carrier := if i ∈ range n then ⊤ else ⊥
  have hV : ∀ i x, x ∈ V i ↔ i ∈ range n := fun i x => by
    by_cases h : i ∈ range n
    · exact iff_of_true (by simp only [V, if_pos h]; trivial) h
    · exact iff_of_false (by simp only [V, if_neg h]; exact id) h
  let M : HamiltonianLoopManifold.{v} m s :=
    ⟨fun i => (N (c i)).restrict (V i) fun γ x hx => (hV i _).2 ((hV i x).1 hx)⟩
  let j' (i : ℕ) : (M.part i).carrier → X := fun x => j (c i) x.1
  have hd' : Pairwise (Function.onFun Disjoint fun i => range (j' i)) := fun i i' hii => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := (hV i x.1).1 x.2
    obtain ⟨k', rfl⟩ := (hV i' y.1).1 y.2
    refine Set.disjoint_left.1 (hdisj (i := c (n k)) (j := c (n k')) fun h => hii ?_)
      ⟨x.1, rfl⟩ ⟨y.1, hy⟩
    rw [hc, hc] at h
    rw [Subtype.ext h]
  have hfind : ∀ k, Nonempty (N k).carrier → ∃ i, i ∈ range n ∧ c i = k := fun k hk =>
    ⟨n ⟨k, hk⟩, ⟨_, rfl⟩, hc _⟩
  have hc' : ⋃ i, range (j' i) = univ := eq_univ_of_forall fun x => by
    obtain ⟨k, y, rfl⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ k, range (j k))
    obtain ⟨i, hi, rfl⟩ := hfind k ⟨y⟩
    exact mem_iUnion.2 ⟨i, ⟨y, (hV i y).2 hi⟩, rfl⟩
  obtain ⟨e, he, hes, -⟩ := existsUnique_homeomorph_carrier M j'
    (fun i => (hj (c i)).comp (V i).isOpenEmbedding') (fun i γ x => hsmul (c i) γ x.1) hd' hc'
  refine ⟨M, e, hes, fun ⟨i, x⟩ => (congrArg Ψ (he i x)).trans (hm (c i) x.1), fun k hk => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hfind k hk
  let f : (N (c i)).carrier ≃ₘ⟮𝓘(ℝ, (N (c i)).Model), 𝓘(ℝ, (N (c i)).Model)⟯ V i :=
    { toFun := fun x => ⟨x, (hV i x).2 hi⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := fun x => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 contMDiffAt_id
      contMDiff_invFun := contMDiff_subtype_val }
  exact ⟨i, f, (Manifold.pullback_comp_form
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) (f.mdifferentiable (by simp))
      (N (c i)).form).symm.trans (Manifold.pullback_id _), fun x => he i (f x)⟩

end StatementNotions.LoopGroup

end
