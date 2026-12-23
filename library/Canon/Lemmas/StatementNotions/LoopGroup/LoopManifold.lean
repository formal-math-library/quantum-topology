/-
The equivalence theorem for loop group spaces of several models.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceObjects
import Canon.Lemmas.StatementNotions.LoopGroup.HolonomyManifold
import Canon.Lemmas.StatementNotions.LoopGroup.Regrouping

/-!
# Loop group spaces of several models

For every group, the trivial one included, loop group spaces of several models with proper moment
maps have compact holonomy manifolds in finitely many dimensions, every such family occurs, and
two spaces are isomorphic exactly when their holonomy manifolds are.

## Main results

* `StatementNotions.LoopGroup.exists_isHolonomyManifold_of_isProperMap`.
* `StatementNotions.LoopGroup.exists_loopManifold_of_compactSpace`.
* `StatementNotions.LoopGroup.isIsomorphic_iff_of_isHolonomyManifold`.
-/

noncomputable section

open Set Function Module LieGroup Filter Topology
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

universe v

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}
  {N N' N'' : HamiltonianLoopManifold.{v} m s}

/-- A smooth map between open subsets of two pieces that pulls back the forms is a local
representative of a map of the disjoint unions. -/
theorem exists_pullsBack_of_opens {e : N.carrier → N'.carrier} {i j : ℕ}
    (V : Opens (N.part i).carrier) (W : Opens (N'.part j).carrier) (f : V → W)
    (hf : ContMDiff 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j).Model) ∞ f)
    (he : ∀ z : V, e ⟨i, z⟩ = ⟨j, f z⟩)
    (hω : Manifold.pullback 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j).Model) f
        (Manifold.pullback 𝓘(ℝ, (N'.part j).Model) 𝓘(ℝ, (N'.part j).Model)
          (Subtype.val : W → (N'.part j).carrier) (N'.part j).form) =
      Manifold.pullback 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N.part i).Model)
        (Subtype.val : V → (N.part i).carrier) (N.part i).form)
    (x : V) :
    ∃ g : (N.part i).carrier → (N'.part (e ⟨i, x⟩).1).carrier,
      (∀ᶠ z in 𝓝 (x : (N.part i).carrier), e ⟨i, z⟩ = ⟨_, g z⟩) ∧
        ContMDiffAt 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model) ∞ g x ∧
          Manifold.pullback 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model) g
            (N'.part (e ⟨i, x⟩).1).form x = (N.part i).form x := by
  classical
  obtain rfl : j = (e ⟨i, x⟩).1 := (congrArg Sigma.fst (he x)).symm
  let g : (N.part i).carrier → (N'.part (e ⟨i, x⟩).1).carrier := fun z =>
    if h : z ∈ V then (f ⟨z, h⟩).1 else (f x).1
  have hg : g ∘ Subtype.val = Subtype.val ∘ f := funext fun z => dif_pos z.2
  have hgs : ContMDiffAt 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model) ∞ g x := by
    refine (contMDiffAt_subtype_iff (x := x)).1 ?_
    show ContMDiffAt _ _ ∞ (g ∘ Subtype.val) x
    rw [hg]
    exact (contMDiff_subtype_val _).comp x (hf x)
  refine ⟨g, ?_, hgs, ?_⟩
  · filter_upwards [V.2.mem_nhds x.2] with z hz
    rw [show g z = (f ⟨z, hz⟩).1 from dif_pos hz]
    exact he ⟨z, hz⟩
  ext u
  have h := congrArg (fun β : (N.part i).Model [⋀^Fin 2]→L[ℝ] ℝ => β u) (congrFun hω x)
  have hl : ∀ (K : HamiltonianLoopSpace.{v} m s) (U : Opens K.carrier) (y : U)
      (w : Fin 2 → K.Model),
      Manifold.pullback 𝓘(ℝ, K.Model) 𝓘(ℝ, K.Model) (Subtype.val : U → K.carrier) K.form y w =
        K.form y w := fun K U y w =>
    (Manifold.pullback_apply _ _ _ _).trans (congrArg (K.form y) (funext fun k => by
      rw [Manifold.mfderiv_opens_subtype_val]
      rfl))
  replace h := (Manifold.pullback_apply (I := 𝓘(ℝ, (N.part i).Model))
    (I' := 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model)) f _ x u).symm.trans (h.trans (hl _ V x u))
  replace h := (hl _ W (f x) _).symm.trans h
  rw [Manifold.pullback_apply]
  have hd : ∀ a : (N.part i).Model,
      mfderiv 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model) g x a =
        mfderiv 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model) f x a := fun a => by
    have h1 := mfderiv_comp_apply x (hgs.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)) a
    have h2 := mfderiv_comp_apply x ((contMDiff_subtype_val (n := ∞) (f x)).mdifferentiableAt
      (by simp)) ((hf x).mdifferentiableAt (by simp)) a
    rw [hg] at h1
    rw [h2, Manifold.mfderiv_opens_subtype_val, Manifold.mfderiv_opens_subtype_val] at h1
    exact h1.symm
  refine Eq.trans ?_ h
  rw [show g x = (f x).1 from dif_pos x.2]
  exact congrArg _ (funext fun k => hd (u k))

/-- Isomorphism of loop group spaces of several models is reflexive. -/
theorem isIsomorphic_refl (N : HamiltonianLoopManifold.{v} m s) : N.IsIsomorphic N := by
  have h : N.PullsBackForm N id := fun i x =>
    ⟨id, Eventually.of_forall fun _ => rfl, contMDiffAt_id,
      congrFun (Manifold.pullback_id (N.part i).form) x⟩
  exact ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl, h, h⟩

/-- Isomorphism of loop group spaces of several models is symmetric. -/
theorem isIsomorphic_symm (h : N.IsIsomorphic N') : N'.IsIsomorphic N := by
  obtain ⟨e, hs, hm, h₁, h₂⟩ := h
  refine ⟨e.symm, fun γ y => e.injective ?_, fun y => ?_, h₂, h₁⟩
  · rw [e.apply_symm_apply, hs, e.apply_symm_apply]
  · rw [← hm, e.apply_symm_apply]

/-- Maps that pull back the forms compose. -/
theorem pullsBackForm_comp {e : N.carrier → N'.carrier} {e' : N'.carrier → N''.carrier}
    (h : N.PullsBackForm N' e) (h' : N'.PullsBackForm N'' e') :
    N.PullsBackForm N'' (e' ∘ e) := by
  intro i x
  obtain ⟨f, hf, hfs, hfω⟩ := h i x
  have hx : e ⟨i, x⟩ = ⟨_, f x⟩ := hf.self_of_nhds
  obtain ⟨g, hg, hgs, hgω⟩ := h' _ (f x)
  have hgf : ∀ᶠ z in 𝓝 x, (e' ∘ e) ⟨i, z⟩ = ⟨(e' ⟨(e ⟨i, x⟩).1, f x⟩).1, g (f z)⟩ :=
    (hfs.continuousAt.eventually hg).mp (hf.mono fun z hz hz' => (congrArg e' hz).trans hz')
  have hω : Manifold.pullback 𝓘(ℝ, (N.part i).Model)
      𝓘(ℝ, (N''.part (e' ⟨(e ⟨i, x⟩).1, f x⟩).1).Model) (g ∘ f)
      (N''.part (e' ⟨(e ⟨i, x⟩).1, f x⟩).1).form x = (N.part i).form x := by
    ext u
    rw [Manifold.pullback_apply, ← hfω, Manifold.pullback_apply, ← hgω, Manifold.pullback_apply]
    refine congrArg _ (funext fun k => ?_)
    exact mfderiv_comp_apply x (hgs.mdifferentiableAt (by simp))
      (hfs.mdifferentiableAt (by simp)) (u k)
  have hfst : (e' ⟨(e ⟨i, x⟩).1, f x⟩).1 = ((e' ∘ e) ⟨i, x⟩).1 :=
    congrArg (fun p => (e' p).1) hx.symm
  revert hgf hω
  have hcomp := hgs.comp x hfs
  revert hcomp g hg hgs hgω
  generalize (e' ⟨(e ⟨i, x⟩).1, f x⟩).1 = k at hfst ⊢
  subst hfst
  intro g _ _ _ hs' hgf hω
  exact ⟨g ∘ f, hgf, hs', hω⟩

/-- Isomorphism of loop group spaces of several models is transitive. -/
theorem isIsomorphic_trans (h : N.IsIsomorphic N') (h' : N'.IsIsomorphic N'') :
    N.IsIsomorphic N'' := by
  obtain ⟨e, hs, hm, h₁, h₂⟩ := h
  obtain ⟨e', hs', hm', h₁', h₂'⟩ := h'
  exact ⟨e.trans e', fun γ x => (congrArg e' (hs γ x)).trans (hs' γ (e x)),
    fun x => (hm' (e x)).trans (hm x), pullsBackForm_comp (N' := N') (e := e) (e' := e') h₁ h₁',
    pullsBackForm_comp (N' := N') (e := e'.symm) (e' := e.symm) h₂' h₂⟩

/-- Pieces isomorphic place by place make isomorphic spaces. -/
theorem isIsomorphic_of_forall (h : ∀ i, (N.part i).IsIsomorphic (N'.part i)) :
    N.IsIsomorphic N' := by
  choose e hs hω hΨ using h
  let Φ : N.carrier ≃ₜ N'.carrier :=
    { toFun := fun p => ⟨p.1, e p.1 p.2⟩
      invFun := fun p => ⟨p.1, (e p.1).symm p.2⟩
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).continuous
      continuous_invFun :=
        continuous_sigma fun i => continuous_sigmaMk.comp (e i).symm.continuous }
  refine ⟨Φ, fun γ p => congrArg (Sigma.mk p.1) (hs p.1 γ p.2), fun p => hΨ p.1 p.2, fun i x => ?_,
    fun i x => ?_⟩
  · exact ⟨e i, Eventually.of_forall fun _ => rfl, (e i).contMDiff x, congrFun (hω i) x⟩
  · refine ⟨(e i).symm, Eventually.of_forall fun _ => rfl, (e i).symm.contMDiff x, ?_⟩
    have h1 := Manifold.pullback_comp_form ((e i).mdifferentiable (by simp))
      ((e i).symm.mdifferentiable (by simp)) (N'.part i).form
    rw [hω i, show ⇑(e i) ∘ ⇑(e i).symm = id from funext (e i).apply_symm_apply,
      Manifold.pullback_id] at h1
    exact (congrFun h1 x).symm

/-- An isomorphism keeps properness of the moment map. -/
theorem isProperMap_of_isIsomorphic (h : N.IsIsomorphic N') (hN : IsProperMap N.momentMap) :
    IsProperMap N'.momentMap := by
  obtain ⟨e, -, hm, -, -⟩ := h
  rw [show N'.momentMap = N.momentMap ∘ e.symm from funext fun y => by
    rw [comp_apply, ← hm, e.apply_symm_apply]]
  exact hN.comp e.symm.isProperMap

variable [ConnectedSpace G]

/-- A space of several models with proper moment map is isomorphic to one with a piece in each
dimension of the holonomy manifold. -/
theorem exists_isIsomorphic_forall_isHolonomyManifoldOf (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (N : HamiltonianLoopManifold.{v} m s) (hN : IsProperMap N.momentMap) :
    ∃ (K : HamiltonianLoopManifold.{v} m s) (M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d),
      N.IsIsomorphic K ∧ {d | Nonempty (M d).carrier}.Finite ∧
        ∀ d, IsProperMap (K.part d).momentMap ∧ CompactSpace (M d).carrier ∧
          ∃ q, (M d).IsHolonomyManifoldOf (K.part d) q := by
  obtain ⟨K, M, Φ, V, W, f, ⟨hd, hfin⟩, hs, hΨ, hV, hW, hf⟩ := exists_regrouping hm N.part hN
  refine ⟨⟨K⟩, M, ⟨Φ, fun γ p => hs γ p, fun p => hΨ p, fun j x => ?_, fun d y => ?_⟩, hfin, hd⟩
  · obtain ⟨d, hx⟩ := hV j x
    exact exists_pullsBack_of_opens (N := N) (N' := ⟨K⟩) (e := Φ) (V j d) (W d j) (f j d)
      (f j d).contMDiff (hf j d).1 (hf j d).2 ⟨x, hx⟩
  · obtain ⟨j, hy⟩ := hW d y
    refine exists_pullsBack_of_opens (N := (⟨K⟩ : HamiltonianLoopManifold.{v} m s)) (N' := N)
      (e := Φ.symm) (W d j) (V j d) (f j d).symm (f j d).symm.contMDiff (fun z => ?_) ?_ ⟨y, hy⟩
    · refine Φ.injective ?_
      show Φ (Φ.symm ⟨d, z⟩) = Φ ⟨j, ((f j d).symm z : (N.part j).carrier)⟩
      rw [Φ.apply_symm_apply, (hf j d).1, Diffeomorph.apply_symm_apply]
    · rw [← (hf j d).2, ← Manifold.pullback_comp_form ((f j d).mdifferentiable (by simp))
        ((f j d).symm.mdifferentiable (by simp)),
        show ⇑(f j d) ∘ ⇑(f j d).symm = id from funext (f j d).apply_symm_apply,
        Manifold.pullback_id]

/-- **From loop group spaces to quasi-Hamiltonian spaces.** A space of several models with proper
moment map has a holonomy manifold, compact, with finitely many dimensions. -/
theorem exists_isHolonomyManifold_of_isProperMap (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (N : HamiltonianLoopManifold.{v} m s) (hN : IsProperMap N.momentMap) :
    ∃ M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d, (∀ d, CompactSpace (M d).carrier) ∧
      {d | Nonempty (M d).carrier}.Finite ∧ N.IsHolonomyManifold M := by
  obtain ⟨K, M, hK, hfin, hd⟩ := exists_isIsomorphic_forall_isHolonomyManifoldOf hm N hN
  exact ⟨M, fun d => (hd d).2.1, hfin, isHolonomyManifold_congr (isIsomorphic_symm hK)
    (isHolonomyManifold_of_forall fun d => (hd d).2.2)⟩

/-- **From quasi-Hamiltonian spaces to loop group spaces.** A finite family of compact spaces is
the holonomy manifold of a space of several models with proper moment map. -/
theorem exists_loopManifold_of_compactSpace (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d) (hc : ∀ d, CompactSpace (M d).carrier)
    (hfin : {d | Nonempty (M d).carrier}.Finite) :
    ∃ N : HamiltonianLoopManifold.{v} m s, IsProperMap N.momentMap ∧ N.IsHolonomyManifold M := by
  choose K q hF hH hp using fun d =>
    haveI := hc d
    (M d).exists_isFibreProduct (s := s) hm
  exact ⟨⟨K⟩, (isProperMap_sigma_momentMap_iff K).2 ⟨hp, hfin.subset fun d ⟨x⟩ => ⟨q d x⟩⟩,
    isHolonomyManifold_of_forall fun d => ⟨q d, hH d⟩⟩

/-- **The correspondence on isomorphism classes.** Two spaces of several models with proper moment
maps are isomorphic exactly when their holonomy manifolds are. -/
theorem isIsomorphic_iff_of_isHolonomyManifold (hN : IsProperMap N.momentMap)
    (hN' : IsProperMap N'.momentMap) {M M' : (d : ℕ) → QuasiHamiltonianSpace.{v} m d}
    (h : N.IsHolonomyManifold M) (h' : N'.IsHolonomyManifold M')
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X := by assumption) :
    N.IsIsomorphic N' ↔ ∀ d, (M d).IsIsomorphic (M' d) := by
  refine ⟨fun he => isIsomorphic_of_sigma he h h', fun hM => ?_⟩
  obtain ⟨K, P, hK, -, hP⟩ := exists_isIsomorphic_forall_isHolonomyManifoldOf hm N hN
  obtain ⟨K', P', hK', -, hP'⟩ := exists_isIsomorphic_forall_isHolonomyManifoldOf hm N' hN'
  have hPP' := isIsomorphic_of_sigma (isIsomorphic_symm hK)
    (isHolonomyManifold_of_forall fun d => (hP d).2.2) (isHolonomyManifold_of_isIsomorphic
      (isHolonomyManifold_of_isIsomorphic h hM) (isIsomorphic_of_sigma hK' h'
        (isHolonomyManifold_of_forall fun d => (hP' d).2.2)))
  refine isIsomorphic_trans hK (isIsomorphic_trans (isIsomorphic_of_forall fun d => ?_)
    (isIsomorphic_symm hK'))
  obtain ⟨hp, -, q, hq⟩ := hP d
  obtain ⟨hp', -, q', hq'⟩ := hP' d
  exact (IsHolonomyManifold.exists_diffeomorph_iff m hp hp' hq.1 hq.2 hq'.1 hq'.2).2 (hPP' d)

omit [ConnectedSpace G] in
/-- The quotient by the based loops is the disjoint sum of the holonomy manifold. -/
theorem nonempty_homeomorph_of_isHolonomyManifold (_hN : IsProperMap N.momentMap)
    {M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d} (h : N.IsHolonomyManifold M) :
    Nonempty (HolonomyQuotient E G s N.carrier ≃ₜ Σ d, (M d).carrier) :=
  let ⟨e, _⟩ := h
  ⟨e⟩

end StatementNotions.LoopGroup

end
