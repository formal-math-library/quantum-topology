/-
A finite sum of loop group spaces, regrouped by the dimension of the holonomy manifold.
-/
import Canon.Lemmas.StatementNotions.LoopGroup.OneDimensionSum
import Canon.Lemmas.StatementNotions.LoopGroup.ProperSum

/-!
# Regrouping by dimension

A sum of loop group spaces with proper moment map is, by an equivariant homeomorphism over the
moment maps that is a diffeomorphism of symplectic manifolds piece by piece, a sum with one
summand in each dimension of the holonomy manifold, each with one compact holonomy manifold.

## Main results

* `StatementNotions.LoopGroup.exists_regrouping`.
-/

noncomputable section

open Set Function Module LieGroup Filter Topology
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

universe v

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- A loop group space with proper moment map has only finitely many nonempty parts. -/
theorem finite_nonempty_part {N : HamiltonianLoopSpace.{v} m s} (hN : IsProperMap N.momentMap)
    (P : HolonomyParts N) (e : HolonomyQuotient E G s N.carrier ≃ₜ Σ d, P.part d) :
    {d | Nonempty (P.part d)}.Finite := by
  have := compactSpace_holonomyQuotient hN N.isHamiltonian.momentMap_smul
  have := e.compactSpace
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun d => range (@Sigma.mk ℕ P.part d)) (fun d => isOpen_range_sigmaMk)
    fun p _ => mem_iUnion.2 ⟨p.1, p.2, Sigma.eta p⟩
  refine t.finite_toSet.subset fun d ⟨x⟩ => ?_
  obtain ⟨k, hk, y, hy⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨d, x⟩ : Σ d, P.part d)))
  obtain rfl : k = d := congrArg Sigma.fst hy
  exact hk

/-- **Regrouping by dimension.** -/
theorem exists_regrouping (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (N : ℕ → HamiltonianLoopSpace.{v} m s)
    (hp : IsProperMap fun p : Σ j, (N j).carrier => (N p.1).momentMap p.2) :
    ∃ (K : ℕ → HamiltonianLoopSpace.{v} m s) (M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d)
      (Φ : (Σ j, (N j).carrier) ≃ₜ Σ d, (K d).carrier)
      (V : (j : ℕ) → ℕ → Opens (N j).carrier) (W : (d : ℕ) → ℕ → Opens (K d).carrier)
      (e : ∀ j d, V j d ≃ₘ⟮𝓘(ℝ, (N j).Model), 𝓘(ℝ, (K d).Model)⟯ W d j),
      ((∀ d, IsProperMap (K d).momentMap ∧ CompactSpace (M d).carrier ∧
          ∃ q, (M d).IsHolonomyManifoldOf (K d) q) ∧
        {d | Nonempty (M d).carrier}.Finite) ∧
      (∀ (γ : SobolevLoop E G s) (p : Σ j, (N j).carrier),
        Φ ⟨p.1, γ • p.2⟩ = ⟨(Φ p).1, γ • (Φ p).2⟩) ∧
      (∀ p, (K (Φ p).1).momentMap (Φ p).2 = (N p.1).momentMap p.2) ∧
      (∀ j x, ∃ d, x ∈ V j d) ∧ (∀ d y, ∃ j, y ∈ W d j) ∧
      ∀ j d, (∀ x : V j d, Φ ⟨j, x⟩ = ⟨d, e j d x⟩) ∧
        Manifold.pullback 𝓘(ℝ, (N j).Model) 𝓘(ℝ, (K d).Model) (e j d)
            (Manifold.pullback 𝓘(ℝ, (K d).Model) 𝓘(ℝ, (K d).Model)
              (Subtype.val : W d j → (K d).carrier) (K d).form) =
          Manifold.pullback 𝓘(ℝ, (N j).Model) 𝓘(ℝ, (N j).Model)
            (Subtype.val : V j d → (N j).carrier) (N j).form := by
  obtain ⟨hpN, hfinN⟩ := (isProperMap_sigma_momentMap_iff N).1 hp
  choose P eP hP using fun j => HolonomyParts.exists_of_isProperMap hm (N j) (hpN j)
  choose hPq hPc τ hτ huniq hQ using hP
  -- one space in each dimension
  choose K W hW M' qM hWd hWc hKp hM'c hM'H hiso using fun d =>
    exists_sum_of_dimension hm (fun j => (N j).restrict ((P j).preimage d) ((P j).smul_mem d))
      (fun j => (P j).space d (τ j d) (hQ j d)) (fun j => (P j).proj d)
      (fun j => (P j).isHolonomyManifold d)
      (fun j => (N j).isProperMap_restrict (hpN j) (P j).pairwise_disjoint (P j).iSup_eq_top d)
      (hfinN.subset fun j ⟨x⟩ => ⟨x.1⟩)
  choose f₀ hfs hff hfΨ using hiso
  let f : ∀ j d, (P j).preimage d ≃ₘ⟮𝓘(ℝ, (N j).Model), 𝓘(ℝ, (K d).Model)⟯ W d j :=
    fun j d => f₀ d j
  choose i hi using fun p : Σ j, (N j).carrier => Opens.mem_iSup.1
    ((P p.1).iSup_eq_top ▸ Opens.mem_top p.2 : p.2 ∈ ⨆ d, (P p.1).preimage d)
  choose k hk using fun p : Σ d, (K d).carrier => Opens.mem_iSup.1
    (hWc p.1 ▸ Opens.mem_top p.2 : p.2 ∈ ⨆ j, W p.1 j)
  let fwd : (Σ j, (N j).carrier) → Σ d, (K d).carrier :=
    fun p => ⟨i p, (f p.1 (i p) ⟨p.2, hi p⟩).1⟩
  let bwd : (Σ d, (K d).carrier) → Σ j, (N j).carrier :=
    fun p => ⟨k p, ((f (k p) p.1).symm ⟨p.2, hk p⟩).1⟩
  have hto' : ∀ j x d (hx : x ∈ (P j).preimage d),
      fwd ⟨j, x⟩ = ⟨d, (f j d ⟨x, hx⟩).1⟩ := fun j x d hx => by
    obtain rfl : i ⟨j, x⟩ = d :=
      (P j).pairwise_disjoint.eq fun h => h.le_bot ⟨hi ⟨j, x⟩, hx⟩
    rfl
  have hto : ∀ j d (x : (P j).preimage d), fwd ⟨j, x⟩ = ⟨d, (f j d x).1⟩ :=
    fun j d x => hto' j x.1 d x.2
  have hfrom' : ∀ d y j (hy : y ∈ W d j), bwd ⟨d, y⟩ = ⟨j, ((f j d).symm ⟨y, hy⟩).1⟩ :=
    fun d y j hy => by
      obtain rfl : k ⟨d, y⟩ = j := (hWd d).eq fun h => h.le_bot ⟨hk ⟨d, y⟩, hy⟩
      rfl
  have hfrom : ∀ d j (y : W d j), bwd ⟨d, y⟩ = ⟨j, ((f j d).symm y).1⟩ :=
    fun d j y => hfrom' d y.1 j y.2
  have hcont : Continuous fwd := continuous_sigma fun j =>
      continuous_iff_continuousAt.2 fun x => by
    have hx : x ∈ (P j).preimage (i ⟨j, x⟩) := hi ⟨j, x⟩
    refine (((P j).preimage _).2.isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := (⟨x, hx⟩ : (P j).preimage (i ⟨j, x⟩)))).1 ?_
    have h : Continuous fun z : (P j).preimage (i ⟨j, x⟩) =>
        (⟨i ⟨j, x⟩, (f j (i ⟨j, x⟩) z).1⟩ : Σ d, (K d).carrier) :=
      continuous_sigmaMk.comp (continuous_subtype_val.comp (f j (i ⟨j, x⟩)).continuous)
    exact (h.congr fun z => (hto j _ z).symm).continuousAt
  have hcont' : Continuous bwd := continuous_sigma fun d =>
      continuous_iff_continuousAt.2 fun y => by
    have hy : y ∈ W d (k ⟨d, y⟩) := hk ⟨d, y⟩
    refine ((W d _).2.isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := (⟨y, hy⟩ : W d (k ⟨d, y⟩)))).1 ?_
    have h : Continuous fun z : W d (k ⟨d, y⟩) =>
        (⟨k ⟨d, y⟩, ((f (k ⟨d, y⟩) d).symm z).1⟩ : Σ j, (N j).carrier) :=
      continuous_sigmaMk.comp (continuous_subtype_val.comp (f (k ⟨d, y⟩) d).symm.continuous)
    exact (h.congr fun z => (hfrom d _ z).symm).continuousAt
  let Φ : (Σ j, (N j).carrier) ≃ₜ Σ d, (K d).carrier :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun p => by
        refine ((hfrom _ p.1 (f p.1 (i p) ⟨p.2, hi p⟩))).trans ?_
        rw [Diffeomorph.symm_apply_apply]
      right_inv := fun p => by
        refine ((hto _ p.1 ((f (k p) p.1).symm ⟨p.2, hk p⟩))).trans ?_
        rw [Diffeomorph.apply_symm_apply]
      continuous_toFun := hcont
      continuous_invFun := hcont' }
  refine ⟨K, M', Φ, fun j d => (P j).preimage d, W, f,
    ⟨fun d => ⟨hKp d, hM'c d, qM d, hM'H d⟩, ?_⟩,
    fun γ p => ?_, fun p => hfΨ (i p) p.1 ⟨p.2, hi p⟩, fun j x => ⟨i ⟨j, x⟩, hi ⟨j, x⟩⟩,
    fun d y => ⟨k ⟨d, y⟩, hk ⟨d, y⟩⟩, fun j d => ⟨hto j d, hff d j⟩⟩
  · refine (hfinN.biUnion fun j _ => finite_nonempty_part (hpN j) (P j) (eP j)).subset ?_
    rintro d ⟨p⟩
    obtain ⟨y, -⟩ := (hM'H d).1.surjective p
    let x := (f (k ⟨d, y⟩) d).symm ⟨y, hk ⟨d, y⟩⟩
    exact mem_iUnion₂.2 ⟨k ⟨d, y⟩, ⟨x.1⟩, ⟨(P _).proj d x⟩⟩
  · show fwd ⟨p.1, γ • p.2⟩ = ⟨i p, γ • (f p.1 (i p) ⟨p.2, hi p⟩).1⟩
    rw [hto' p.1 (γ • p.2) (i p) ((P p.1).smul_mem _ γ p.2 (hi p))]
    exact congrArg (fun z : W (i p) p.1 => (⟨i p, z.1⟩ : Σ d, (K d).carrier))
      (hfs (i p) p.1 γ ⟨p.2, hi p⟩)

end StatementNotions.LoopGroup

end
