import Canon.Geometry.Manifold.StructuredManifold.SubmersionPullback

/-!
# Vertical tangent vectors lift along pullbacks of submersions of structured manifolds

For every site of structured manifolds `S` (`StructuredManifoldSite`), with its reduction functor
`ℜ` to smooth manifolds, and every pullback square of `S`

```
P --g'--> N
|         |
q'        p
v         v
U --g---> V
```

in which `p` is a submersion with `d`-dimensional fibres, the reduced square has the tangent
property of a pullback: a tangent vector of `ℜ(N)` at `ℜ(g')(y)` which `ℜ(p)` kills is the image
under `ℜ(g')` of a tangent vector of `ℜ(P)` at `y` which `ℜ(q')` kills
(`StructuredManifoldSite.exists_mfderiv_eq_of_isPullback`). Nothing is assumed of `S` beyond its
axioms; in particular the reduction is not assumed to preserve the pullback.

The proof is local. Around `ℜ(g')(y)` the submersion `p` is a projection `ι(D) × U₀ → U₀` followed
by an open embedding of `U₀` into `V`. Open embeddings of `S` are monomorphisms through which
morphisms with small enough range factor (`IsOpenEmbedding.mono`, `IsOpenEmbedding.exists_lift`),
so the part of `P` over the chart receives a map from the product `ι(D) × U'`, where `U'` is the
part of `U` over `U₀`, and maps to it, the composite being the inclusion into `P`. The reduction
preserves finite products, hence it carries the square of the two projections
`ι(D) × U' → U'` and `ι(D) × U₀ → U₀` to a pullback square of manifolds
(`isPullback_reduction_prod_map`), where vertical vectors lift.
-/

open CategoryTheory Limits Topology
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite

open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

variable {S : StructuredManifoldSite}

/-- A morphism whose reduction takes its values in the range of the reduction of an open embedding
factors through that open embedding. -/
theorem IsOpenEmbedding.exists_lift {T Z X : S.C} {a : Z ⟶ X}
    (ha : StructuredManifoldSite.IsOpenEmbedding a) (f : T ⟶ X)
    (hf : ∀ w, S.reduction.map f w ∈ Set.range (S.reduction.map a)) :
    ∃ k : T ⟶ Z, k ≫ a = f := by
  let m : S.reduction.obj T → S.reduction.obj Z := fun w => (hf w).choose
  have hm : ∀ w, S.reduction.map a (m w) = S.reduction.map f w := fun w => (hf w).choose_spec
  let m' : S.reduction.obj T ⟶ S.reduction.obj Z :=
    (⟨m, contMDiff_of_comp_eq ha.2 _ m hm⟩ :
      C^∞⟮𝓡 (S.reduction.obj T).dim, S.reduction.obj T; 𝓡 (S.reduction.obj Z).dim,
        S.reduction.obj Z⟯)
  have hfac : S.reduction.map f = m' ≫ S.reduction.map a :=
    Eq.symm (ContMDiffMap.ext fun t => hm t)
  have := ha.1
  exact ⟨Functor.IsStronglyCartesian.map S.reduction (S.reduction.map a) a hfac f,
    Functor.IsStronglyCartesian.fac S.reduction (S.reduction.map a) a hfac f⟩

/-- Open embeddings of structured manifolds are monomorphisms. -/
theorem IsOpenEmbedding.mono {Z X : S.C} {a : Z ⟶ X}
    (ha : StructuredManifoldSite.IsOpenEmbedding a) : Mono a := by
  refine ⟨fun {T} χ₁ χ₂ h => ?_⟩
  have := ha.1
  have hred : S.reduction.map χ₂ = S.reduction.map χ₁ := by
    refine ContMDiffMap.ext fun w => ha.2.1.injective ?_
    have := congrArg (fun φ : T ⟶ X => S.reduction.map φ w) h
    simp only [Functor.map_comp] at this
    exact this.symm
  have : S.reduction.IsHomLift (S.reduction.map χ₁) χ₂ := by
    rw [← hred]; infer_instance
  exact Functor.IsStronglyCartesian.ext S.reduction (S.reduction.map a) a (S.reduction.map χ₁) h

/-- The reduction of a product square is a pullback square of manifolds. -/
theorem isPullback_reduction_prod_map (A : S.C) {B B' : S.C} (f : B' ⟶ B) :
    IsPullback (S.reduction.map (prod.map (𝟙 A) f)) (S.reduction.map prod.snd)
      (S.reduction.map prod.snd) (S.reduction.map f) := by
  have t : IsTerminal (S.reduction.obj (⊤_ S.C)) := isLimitOfHasTerminalOfPreservesLimit S.reduction
  have h1 : IsPullback (S.reduction.map (prod.fst : A ⨯ B ⟶ A)) (S.reduction.map prod.snd)
      (t.from _) (t.from _) :=
    IsPullback.of_is_product' (isLimitOfHasBinaryProductOfPreservesLimit S.reduction A B) t
  have h2 : IsPullback (S.reduction.map (prod.fst : A ⨯ B' ⟶ A)) (S.reduction.map prod.snd)
      (t.from _) (t.from _) :=
    IsPullback.of_is_product' (isLimitOfHasBinaryProductOfPreservesLimit S.reduction A B') t
  refine IsPullback.of_right ?_ ?_ h1
  · have e1 : S.reduction.map (prod.map (𝟙 A) f) ≫ S.reduction.map prod.fst =
        S.reduction.map prod.fst := by
      rw [← Functor.map_comp, prod.map_fst, Category.comp_id]
    have e2 : S.reduction.map f ≫ t.from _ = t.from _ := t.hom_ext _ _
    rw [e1, e2]
    exact h2
  · rw [← Functor.map_comp, ← Functor.map_comp, prod.map_snd]

/-- The projection of a product of an embedded cartesian space of dimension `d` with a structured
cartesian space is a submersion with `d`-dimensional fibres. -/
theorem isSubmersion_prod_snd {d : ℕ} {D : SmallSmoothManifoldCat}
    (hD : D.IsDiffeomorphicEuclidean d) {U : S.C} (hU : S.cartesian U) :
    IsSubmersion d (prod.snd : S.embedding.obj D ⨯ U ⟶ U) := by
  refine generate_mem_topology _ (fun _ f hf => hf.1) fun x => ⟨_, 𝟙 _, ⟨isOpenEmbedding_of_isIso _,
    D, U, 𝟙 U, Iso.refl _, hD, hU, isOpenEmbedding_of_isIso _, ?_⟩, x, ?_⟩
  · simp
  · rw [S.reduction.map_id]; rfl

/-- Vertical tangent vectors lift along pullbacks of submersions: for a pullback square of
structured manifolds along a submersion `p`, every tangent vector at `ℜ(g')(y)` of the reduction
that `ℜ(p)` kills is the image under `ℜ(g')` of a tangent vector at `y` that `ℜ(q')` kills. -/
theorem exists_mfderiv_eq_of_isPullback {d : ℕ} {P N U V : S.C} {g' : P ⟶ N} {q' : P ⟶ U}
    {p : N ⟶ V} {g : U ⟶ V} (hpb : IsPullback g' q' p g) (hp : IsSubmersion d p)
    (y : S.reduction.obj P)
    (v : TangentSpace (𝓡 (S.reduction.obj N).dim) (S.reduction.map g' y))
    (hv : mfderiv (𝓡 (S.reduction.obj N).dim) (𝓡 (S.reduction.obj V).dim) (S.reduction.map p)
      (S.reduction.map g' y) v = 0) :
    ∃ u : TangentSpace (𝓡 (S.reduction.obj P).dim) y,
      mfderiv (𝓡 (S.reduction.obj P).dim) (𝓡 (S.reduction.obj U).dim) (S.reduction.map q')
        y u = 0 ∧
      mfderiv (𝓡 (S.reduction.obj P).dim) (𝓡 (S.reduction.obj N).dim) (S.reduction.map g')
        y u = v := by
  -- a chart of the submersion around `ℜ(g')(y)`
  obtain ⟨Z, a₀, ha₀, z₀, hz₀⟩ := exists_mem_range_of_mem hp (S.reduction.map g' y)
  obtain ⟨V', l, a, ⟨ha, D, U₀, b, e, hD, hU₀, hb, hfac⟩, rfl⟩ := ha₀
  -- the part `P'` of `P` over the chart
  let OP : TopologicalSpace.Opens (S.reduction.obj P) :=
    ⟨S.reduction.map g' ⁻¹' Set.range (S.reduction.map a),
      ha.2.1.isOpen_range.preimage (S.reduction.map g').contMDiff.continuous⟩
  obtain ⟨P', j, hj, hjr⟩ :=
    exists_isOpenEmbedding_lift (subIncl _ OP) (subIncl_isOpenEmbedding _ OP)
  have hjmem : ∀ w, S.reduction.map (j ≫ g') w ∈ Set.range (S.reduction.map a) := by
    intro w
    obtain ⟨u, hu⟩ : S.reduction.map j w ∈ Set.range (subIncl _ OP) := hjr ▸ ⟨w, rfl⟩
    rw [Functor.map_comp]
    show S.reduction.map g' (S.reduction.map j w) ∈ _
    rw [← hu]
    exact (subDiffeo _ OP u).2
  obtain ⟨y', hy'⟩ : y ∈ Set.range (S.reduction.map j) := by
    rw [hjr]
    refine mem_range_subIncl _ OP ⟨S.reduction.map l z₀, ?_⟩
    rw [← hz₀, Functor.map_comp]; rfl
  -- the part `U'` of `U` over the base of the chart
  let OU : TopologicalSpace.Opens (S.reduction.obj U) :=
    ⟨S.reduction.map g ⁻¹' Set.range (S.reduction.map b),
      hb.2.1.isOpen_range.preimage (S.reduction.map g).contMDiff.continuous⟩
  obtain ⟨U', i, hi, hir⟩ :=
    exists_isOpenEmbedding_lift (subIncl _ OU) (subIncl_isOpenEmbedding _ OU)
  have himem : ∀ w, S.reduction.map (i ≫ g) w ∈ Set.range (S.reduction.map b) := by
    intro w
    obtain ⟨u, hu⟩ : S.reduction.map i w ∈ Set.range (subIncl _ OU) := hir ▸ ⟨w, rfl⟩
    rw [Functor.map_comp]
    show S.reduction.map g (S.reduction.map i w) ∈ _
    rw [← hu]
    exact (subDiffeo _ OU u).2
  -- the comparison maps
  obtain ⟨k, hk⟩ := ha.exists_lift (j ≫ g') hjmem
  obtain ⟨g₀, hg₀⟩ := hb.exists_lift (i ≫ g) himem
  have hkb : (k ≫ e.hom ≫ prod.snd) ≫ b = (j ≫ q') ≫ g := by
    rw [Category.assoc, Category.assoc, ← hfac, ← Category.assoc, hk, Category.assoc,
      Category.assoc, hpb.w]
  have hρmem : ∀ w, S.reduction.map (j ≫ q') w ∈ Set.range (S.reduction.map i) := by
    intro w
    rw [hir]
    refine mem_range_subIncl _ OU ⟨S.reduction.map (k ≫ e.hom ≫ prod.snd) w, ?_⟩
    have h := congrArg (fun φ : P' ⟶ V => S.reduction.map φ w) hkb
    rw [Functor.map_comp, Functor.map_comp _ (j ≫ q') g] at h
    exact h
  obtain ⟨ρ, hρ⟩ := hi.exists_lift (j ≫ q') hρmem
  have hσw : (prod.map (𝟙 (S.embedding.obj D)) g₀ ≫ e.inv ≫ a) ≫ p = (prod.snd ≫ i) ≫ g := by
    rw [Category.assoc, Category.assoc, hfac, e.inv_hom_id_assoc, prod.map_snd_assoc, hg₀,
      Category.assoc]
  let σ : S.embedding.obj D ⨯ U' ⟶ P := hpb.lift _ _ hσw
  let θ : P' ⟶ S.embedding.obj D ⨯ U' := prod.lift (k ≫ e.hom ≫ prod.fst) ρ
  have hθ : θ ≫ prod.map (𝟙 (S.embedding.obj D)) g₀ = k ≫ e.hom := by
    have := hb.mono
    apply Limits.prod.hom_ext
    · simp only [θ, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · rw [← cancel_mono b]
      simp only [θ, Category.assoc, prod.map_snd, prod.lift_snd_assoc]
      rw [hg₀, ← Category.assoc, hρ]
      simpa only [Category.assoc] using hkb.symm
  have hθσ : θ ≫ σ = j := by
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, ← Category.assoc, hθ, Category.assoc,
        e.hom_inv_id_assoc, hk]
    · rw [Category.assoc, hpb.lift_snd, ← Category.assoc, prod.lift_snd, hρ]
  -- the points over `y`
  set c : S.reduction.obj V' := S.reduction.map k y' with hc_def
  have hc : S.reduction.map a c = S.reduction.map g' y := by
    rw [← hy']
    have h := congrArg (fun φ : P' ⟶ N => S.reduction.map φ y') hk
    rw [Functor.map_comp, Functor.map_comp _ j g'] at h
    exact h
  set z : S.reduction.obj (S.embedding.obj D ⨯ U') := S.reduction.map θ y' with hz_def
  have hzσ : S.reduction.map σ z = y := by
    rw [← hy']
    have h := congrArg (fun φ : P' ⟶ P => S.reduction.map φ y') hθσ
    rw [Functor.map_comp] at h
    exact h
  have hzm : S.reduction.map (prod.map (𝟙 (S.embedding.obj D)) g₀) z = S.reduction.map e.hom c := by
    have h := congrArg (fun φ : P' ⟶ S.embedding.obj D ⨯ U₀ => S.reduction.map φ y') hθ
    rw [Functor.map_comp, Functor.map_comp _ k e.hom] at h
    exact h
  -- the tangent vectors
  let ea := (ha.2.2 c).mfderivToContinuousLinearEquiv smoothness_ne_zero
  let v₁ : TangentSpace (𝓡 (S.reduction.obj V').dim) c := ea.symm v
  have hv₁ : mfderiv (𝓡 (S.reduction.obj V').dim) (𝓡 (S.reduction.obj N).dim)
      (S.reduction.map a) c v₁ = v := ea.apply_symm_apply v
  have h0 : mfderiv (𝓡 (S.reduction.obj V').dim) (𝓡 (S.reduction.obj U₀).dim)
      (S.reduction.map (e.hom ≫ prod.snd)) c v₁ = 0 := by
    let eb := (hb.2.2 (S.reduction.map (e.hom ≫ prod.snd) c)).mfderivToContinuousLinearEquiv
      smoothness_ne_zero
    have h1 : mfderiv (𝓡 (S.reduction.obj U₀).dim) (𝓡 (S.reduction.obj V).dim)
        (S.reduction.map b) (S.reduction.map (e.hom ≫ prod.snd) c)
        (mfderiv (𝓡 (S.reduction.obj V').dim) (𝓡 (S.reduction.obj U₀).dim)
          (S.reduction.map (e.hom ≫ prod.snd)) c v₁) = 0 := by
      rw [← mfderiv_hom_comp_apply _ _ _ rfl, ← Functor.map_comp, Category.assoc, ← hfac,
        Functor.map_comp _ a p, mfderiv_hom_comp_apply _ _ _ hc, hv₁]
      exact hv
    exact eb.injective (h1.trans (map_zero eb).symm)
  let v₂ : TangentSpace (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim)
      (S.reduction.map (prod.map (𝟙 (S.embedding.obj D)) g₀) z) :=
    mfderiv (𝓡 (S.reduction.obj V').dim) (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim)
      (S.reduction.map e.hom) c v₁
  have hv₂ : mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim)
      (𝓡 (S.reduction.obj U₀).dim) (S.reduction.map prod.snd)
      (S.reduction.map (prod.map (𝟙 (S.embedding.obj D)) g₀) z) v₂ = 0 := by
    rw [mfderiv_congr_pt _ hzm]
    show mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim)
      (𝓡 (S.reduction.obj U₀).dim) (S.reduction.map prod.snd) (S.reduction.map e.hom c)
      (mfderiv (𝓡 (S.reduction.obj V').dim) (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim)
        (S.reduction.map e.hom) c v₁) = 0
    rw [← mfderiv_hom_comp_apply _ _ _ rfl, ← Functor.map_comp]
    exact h0
  obtain ⟨w₀, hw₀0, hw₀⟩ := Sanity.exists_mfderiv_eq d
    (isPullback_reduction_prod_map (S.embedding.obj D) g₀)
    (isSubmersion_reduction_map (isSubmersion_prod_snd hD hU₀)) z v₂ hv₂
  refine ⟨mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U')).dim)
    (𝓡 (S.reduction.obj P).dim) (S.reduction.map σ) z w₀, ?_, ?_⟩
  · rw [← mfderiv_hom_comp_apply _ _ _ hzσ, ← Functor.map_comp, hpb.lift_snd, Functor.map_comp,
      mfderiv_hom_comp_apply _ _ _ rfl, hw₀0, map_zero]
    rfl
  · have h1 : mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim)
        (𝓡 (S.reduction.obj N).dim) (S.reduction.map (e.inv ≫ a)) (S.reduction.map e.hom c)
        (mfderiv (𝓡 (S.reduction.obj V').dim)
          (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim) (S.reduction.map e.hom) c v₁) =
        v := by
      have hinv : mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim)
          (𝓡 (S.reduction.obj V').dim) (S.reduction.map e.inv) (S.reduction.map e.hom c)
          (mfderiv (𝓡 (S.reduction.obj V').dim)
            (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim) (S.reduction.map e.hom) c v₁) =
          v₁ := mfderiv_inv_hom (S.reduction.mapIso e) c rfl v₁
      rw [Functor.map_comp _ e.inv a,
        mfderiv_hom_comp_apply (S.reduction.map e.inv) (S.reduction.map a) _
          (show S.reduction.map e.inv (S.reduction.map e.hom c) = c from
            congrArg (fun φ : S.reduction.obj V' ⟶ S.reduction.obj V' => φ c)
              (S.reduction.mapIso e).hom_inv_id),
        hinv, hv₁]
    rw [← mfderiv_hom_comp_apply _ _ _ hzσ, ← Functor.map_comp, hpb.lift_fst,
      Functor.map_comp _ (prod.map (𝟙 (S.embedding.obj D)) g₀) (e.inv ≫ a),
      mfderiv_hom_comp_apply _ _ _ rfl, hw₀]
    exact (mfderiv_congr_pt _ hzm _).trans h1

end StructuredManifoldSite
