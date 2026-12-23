import Canon.Lemmas.Manifold.InclusionSite
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Models.TangentOrientationDichotomy
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The sheaf of orientations on the site of `d`-manifolds

Orientations of manifolds pull back along local diffeomorphisms, and they glue: on the site
`ManifoldWithInclusions d` of `d`-manifolds and open embeddings they form a sheaf.

* `TangentOrientation.exists_frame_of_isLocalDiffeomorphAt`: a local diffeomorphism carries
  continuous frames of constant sign along.
* `TangentOrientation.pullback`, `TangentOrientation.isPreservedBy_iff_eq_pullback`: the orientation
  pulled back along a local diffeomorphism is the only one that the map preserves.
* `ManifoldWithInclusions.orientations`, `ManifoldWithInclusions.isSheaf_orientations`,
  `ManifoldWithInclusions.isStack_orientations`: the orientations of `d`-manifolds form a sheaf for
  the open-cover topology, and their discrete categories a stack.
-/

universe u

open CategoryTheory Manifold Module Set Topology Opposite
open scoped ContDiff

noncomputable section

namespace TangentOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {m : ℕ}

/-- A map that is a local diffeomorphism at `x₀` and respects the signs of frames near `x₀` carries
a continuous frame of constant sign near `x₀` to one near `f x₀`. -/
theorem exists_frame_of_isLocalDiffeomorphAt {f : M → N} {x₀ : M}
    (hf : IsLocalDiffeomorphAt I I ∞ f x₀)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin m)}
    {o' : ∀ y : N, Orientation ℝ (TangentSpace I y) (Fin m)}
    (h : ∀ᶠ x in 𝓝 x₀, ∀ (b : Basis (Fin m) ℝ (TangentSpace I x))
      (b' : Basis (Fin m) ℝ (TangentSpace I (f x))), (∀ i, b' i = mfderiv I I f x (b i)) →
        (b.orientation = o x ↔ b'.orientation = o' (f x)))
    (ho : ∃ U ∈ 𝓝 x₀, ∃ v : Fin m → M → TangentBundle I M, (∀ i, ContinuousOn (v i) U) ∧
      ∃ s : Bool, ∀ x ∈ U, ∃ b : Basis (Fin m) ℝ (TangentSpace I x),
        (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧ (b.orientation = o x ↔ s)) :
    ∃ U ∈ 𝓝 (f x₀), ∃ v : Fin m → N → TangentBundle I N, (∀ i, ContinuousOn (v i) U) ∧
      ∃ s : Bool, ∀ y ∈ U, ∃ b : Basis (Fin m) ℝ (TangentSpace I y),
        (∀ i, (v i y).proj = y ∧ b i = (v i y).2) ∧ (b.orientation = o' y ↔ s) := by
  obtain ⟨Φ, hx₀, hΦ⟩ := hf
  obtain ⟨U, hU, v, hv, s, hs⟩ := ho
  have hfs : ContMDiffOn I I ∞ f Φ.source := Φ.contMDiffOn.congr hΦ
  have ht : Filter.Tendsto Φ.toPartialEquiv.symm (𝓝 (f x₀)) (𝓝 x₀) := by
    rw [hΦ hx₀]
    exact Φ.toOpenPartialHomeomorph.tendsto_symm hx₀
  have hvx {i : Fin m} {x : M} {b : Basis (Fin m) ℝ (TangentSpace I x)}
      (hb : (v i x).proj = x ∧ b i = (v i x).2) : v i x = ⟨x, b i⟩ := by
    generalize v i x = p at hb
    obtain ⟨p, w⟩ := p
    obtain ⟨rfl, hw⟩ := hb
    exact congrArg (Bundle.TotalSpace.mk _) hw.symm
  refine ⟨_, Filter.inter_mem (ht (Filter.inter_mem hU h))
    (hΦ hx₀ ▸ Φ.open_target.mem_nhds (Φ.map_source hx₀)),
    fun i y => tangentMapWithin I I f Φ.source (v i (Φ.toPartialEquiv.symm y)), fun i => ?_, s, ?_⟩
  · refine (hfs.continuousOn_tangentMapWithin (by simp) Φ.open_source.uniqueMDiffOn).comp
      ((hv i).comp (Φ.toOpenPartialHomeomorph.continuousOn_symm.mono inter_subset_right)
        fun y hy => hy.1.1) fun y hy => ?_
    obtain ⟨b, hb, -⟩ := hs _ hy.1.1
    change (v i (Φ.toPartialEquiv.symm y)).proj ∈ Φ.source
    rw [(hb i).1]
    exact Φ.map_target hy.2
  · intro y hy
    obtain ⟨x, hxU, hx, hxΦ, rfl⟩ : ∃ x ∈ U, (∀ (b : Basis (Fin m) ℝ (TangentSpace I x))
        (b' : Basis (Fin m) ℝ (TangentSpace I (f x))), (∀ i, b' i = mfderiv I I f x (b i)) →
          (b.orientation = o x ↔ b'.orientation = o' (f x))) ∧ x ∈ Φ.source ∧ f x = y :=
      ⟨_, hy.1.1, hy.1.2, Φ.map_target hy.2,
        (hΦ (Φ.map_target hy.2)).trans (Φ.right_inv hy.2)⟩
    have hxx : Φ.toPartialEquiv.symm (f x) = x := by
      rw [hΦ hxΦ]
      exact Φ.left_inv hxΦ
    obtain ⟨b, hb, hbs⟩ := hs x hxU
    let A := (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (I := I) (J := I) (n := ∞) ⟨Φ, hxΦ, hΦ⟩ (by simp) : TangentSpace I x ≃L[ℝ] _).toLinearEquiv
    have hA : ∀ w, A w = mfderiv I I f x w := fun _ => rfl
    have hv' (i : Fin m) : tangentMapWithin I I f Φ.source (v i (Φ.toPartialEquiv.symm (f x))) =
        ⟨f x, A (b i)⟩ := by
      rw [hxx, hvx (hb i), tangentMapWithin]
      exact congrArg (Bundle.TotalSpace.mk _)
        (by rw [mfderivWithin_of_isOpen Φ.open_source hxΦ]; rfl)
    refine ⟨b.map A, fun i => ?_, (hx b _ fun i => (b.map_apply A i).trans (hA _)).symm.trans hbs⟩
    change (tangentMapWithin I I f Φ.source (v i (Φ.toPartialEquiv.symm (f x)))).proj = f x ∧
      b.map A i = (tangentMapWithin I I f Φ.source (v i (Φ.toPartialEquiv.symm (f x)))).2
    rw [hv' i]
    exact ⟨rfl, b.map_apply A i⟩

/-- The derivative of a local diffeomorphism, as a linear isomorphism. -/
def derivEquiv {f : M → N} (hf : IsLocalDiffeomorph I I ∞ f) (x : M) :
    TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x) :=
  ((hf x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv

/-- A local diffeomorphism preserves orientations exactly when its derivatives carry the orientation
of the source to that of the target. -/
theorem isPreservedBy_iff_map_derivEquiv {f : M → N} (hf : IsLocalDiffeomorph I I ∞ f)
    (o : TangentOrientation I M m) (o' : TangentOrientation I N m) :
    o.IsPreservedBy o' f ↔
      ∀ x, Orientation.map (Fin m) (derivEquiv hf x) (o.toFun x) = o'.toFun (f x) := by
  rw [isPreservedBy_iff_map]
  refine ⟨fun h x => h x _ fun _ => rfl, fun h x A hA => ?_⟩
  rw [← h x]
  congr 2
  exact LinearEquiv.ext fun w => hA w

/-- The orientation of the source of a local diffeomorphism `f` pulled back from an orientation of
its target. -/
def pullback (o : TangentOrientation I N m) {f : M → N} (hf : IsLocalDiffeomorph I I ∞ f) :
    TangentOrientation I M m where
  toFun x := Orientation.map (Fin m) (derivEquiv hf x).symm (o.toFun (f x))
  exists_frame x₀ := by
    have key {x : M} {y : N} (hxy : f x = y) (b : Basis (Fin m) ℝ (TangentSpace I y))
        (b' : Basis (Fin m) ℝ (TangentSpace I x))
        (h : ∀ i, (mfderiv I I f x (b' i) : E) = b i) : b.orientation = o.toFun y ↔
          b'.orientation = Orientation.map (Fin m) (derivEquiv hf x).symm (o.toFun (f x)) := by
      subst hxy
      have hb : b' = b.map (derivEquiv hf x).symm := Basis.eq_of_apply_eq fun i => by
        rw [b.map_apply, LinearEquiv.eq_symm_apply]
        exact h i
      rw [hb, Basis.orientation_map, (Orientation.map (Fin m) _).injective.eq_iff]
    have h := exists_frame_of_isLocalDiffeomorphAt (hf x₀).localInverse_isLocalDiffeomorphAt
      (o := o.toFun) (o' := fun x => Orientation.map (Fin m) (derivEquiv hf x).symm (o.toFun (f x)))
      (Filter.mem_of_superset ((hf x₀).localInverse_open_source.mem_nhds
        (hf x₀).localInverse_mem_source) fun y hy b b' hb => ?_) (o.exists_frame _)
    · rwa [(hf x₀).localInverse_left_inv (hf x₀).localInverse_mem_target] at h
    · refine key ((hf x₀).localInverse_right_inv hy) b b' fun i => ?_
      have h1 := mfderiv_comp y ((hf _).mdifferentiableAt (by simp))
        ((hf x₀).localInverse.mdifferentiableAt (by simp) hy)
      have h2 : mfderiv I I (f ∘ (hf x₀).localInverse) y = mfderiv I I id y :=
        (Filter.eventuallyEq_of_mem ((hf x₀).localInverse_open_source.mem_nhds hy)
          (hf x₀).localInverse_eqOn_right).mfderiv_eq
      rw [hb i]
      refine (congrArg (fun L : E →L[ℝ] E => L (b i)) h1).symm.trans ?_
      refine (congrArg (fun L : E →L[ℝ] E => L (b i)) h2).trans ?_
      rw [mfderiv_id]
      rfl

/-- The orientation pulled back along a local diffeomorphism is the only one that the map carries to
the given one. -/
theorem isPreservedBy_iff_eq_pullback {f : M → N} (hf : IsLocalDiffeomorph I I ∞ f)
    (o : TangentOrientation I M m) (o' : TangentOrientation I N m) :
    o.IsPreservedBy o' f ↔ o = o'.pullback hf := by
  rw [isPreservedBy_iff_map_derivEquiv hf]
  refine ⟨fun h => ext_toFun fun x => ?_, ?_⟩
  · change o.toFun x = Orientation.map (Fin m) (derivEquiv hf x).symm (o'.toFun (f x))
    rw [← h x, ← Orientation.map_symm, Equiv.symm_apply_apply]
  · rintro rfl x
    change Orientation.map (Fin m) (derivEquiv hf x)
      (Orientation.map (Fin m) (derivEquiv hf x).symm (o'.toFun (f x))) = _
    rw [← Orientation.map_symm, Equiv.apply_symm_apply]

/-- Maps that preserve orientations compose. -/
theorem IsPreservedBy.comp {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {f : M → N} (hf : IsLocalDiffeomorph I I ∞ f) {g : N → P} (hg : IsLocalDiffeomorph I I ∞ g)
    {o : TangentOrientation I M m} {o' : TangentOrientation I N m} {o'' : TangentOrientation I P m}
    (hoo' : o.IsPreservedBy o' f) (ho'o'' : o'.IsPreservedBy o'' g) :
    o.IsPreservedBy o'' (g ∘ f) := by
  intro x b b'' hb
  have h : ∀ i, (b.map (derivEquiv hf x)) i = mfderiv I I f x (b i) := fun i => b.map_apply _ i
  refine (hoo' x b _ h).trans (ho'o'' _ _ b'' fun i => ?_)
  rw [hb i, h i, mfderiv_comp x ((hg _).mdifferentiableAt (by simp))
    ((hf _).mdifferentiableAt (by simp))]
  rfl

end TangentOrientation

namespace ManifoldWithInclusions

variable {d : ℕ}

/-- The presheaf of orientations on the `d`-manifolds: a manifold goes to the orientations of it, an
inclusion to the pull-back of orientations along it. -/
abbrev orientations (d : ℕ) : (ManifoldWithInclusions.{u} d)ᵒᵖ ⥤ Type u where
  obj M := TangentOrientation (𝓡 d) M.unop d
  map g := TypeCat.ofHom fun o ↦ o.pullback (Hom.isLocalDiffeomorph g.unop)
  map_id M := by
    refine TypeCat.homEquiv.injective (funext fun o => ?_)
    refine ((TangentOrientation.isPreservedBy_iff_eq_pullback _ o o).1 fun x b b' hb => ?_).symm
    rw [Basis.eq_of_apply_eq fun i => (hb i).trans (DFunLike.congr_fun (mfderiv_id (x := x)) _)]
    rfl
  map_comp f g := by
    refine TypeCat.homEquiv.injective (funext fun o => ?_)
    exact ((TangentOrientation.isPreservedBy_iff_eq_pullback _ _ o).1 (.comp
      (Hom.isLocalDiffeomorph g.unop) (Hom.isLocalDiffeomorph f.unop)
      ((TangentOrientation.isPreservedBy_iff_eq_pullback _ _ _).2 rfl)
      ((TangentOrientation.isPreservedBy_iff_eq_pullback _ _ _).2 rfl))).symm

/-- Orientations glue along open covers of `d`-manifolds: they form a sheaf for the open-cover
topology. -/
theorem isSheaf_orientations : Presieve.IsSheaf (grothendieckTopology d) (orientations.{u} d) := by
  intro M S hS x hx
  rw [mem_grothendieckTopology_iff] at hS
  have glue (m : M) : ∃ r : Orientation ℝ (TangentSpace (𝓡 d) m) (Fin d),
      ∀ (U : ManifoldWithInclusions.{u} d) (f : U ⟶ M) (hf : S f) (u : U)
        (hu : Hom.toFun f u = m) (A : TangentSpace (𝓡 d) u ≃ₗ[ℝ] TangentSpace (𝓡 d) m),
        (∀ w, (A w : EuclideanSpace ℝ (Fin d)) = mfderiv (𝓡 d) (𝓡 d) (Hom.toFun f) u w) →
          Orientation.map (Fin d) A (TangentOrientation.toFun (x f hf) u) = r := by
    obtain ⟨N, g, hg, p, rfl⟩ := hS m
    refine ⟨Orientation.map (Fin d) (TangentOrientation.derivEquiv (Hom.isLocalDiffeomorph g) p)
      (TangentOrientation.toFun (x g hg) p), fun U f hf u hu A hA => ?_⟩
    obtain ⟨V, h, k, hhk, v, rfl⟩ := exists_comp_eq_comp f g p ⟨u, hu⟩
    have hfg : Hom.toFun f ∘ Hom.toFun k = Hom.toFun g ∘ Hom.toFun h :=
      (congrArg Hom.toFun hhk).symm
    obtain rfl : Hom.toFun k v = u :=
      (Hom.isOpenEmbedding f).injective ((congrFun hfg v).trans hu.symm)
    have hfx := (TangentOrientation.isPreservedBy_iff_map_derivEquiv (Hom.isLocalDiffeomorph k)
      _ _).1 ((TangentOrientation.isPreservedBy_iff_eq_pullback (Hom.isLocalDiffeomorph k)
        _ (x f hf)).2 (hx h k hg hf hhk)) v
    have hgx := (TangentOrientation.isPreservedBy_iff_map_derivEquiv (Hom.isLocalDiffeomorph h)
      _ _).1 ((TangentOrientation.isPreservedBy_iff_eq_pullback (Hom.isLocalDiffeomorph h)
        _ (x g hg)).2 rfl) v
    rw [← hfx, ← hgx, ← Orientation.map_trans_apply, ← Orientation.map_trans_apply]
    congr 2
    refine LinearEquiv.ext fun w => (hA _).trans ?_
    have e := congrArg (fun F : V → M => (mfderiv (𝓡 d) (𝓡 d) F v : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) w) hfg
    have e₁ := mfderiv_comp v ((Hom.isLocalDiffeomorph f _).mdifferentiableAt (by simp))
      ((Hom.isLocalDiffeomorph k v).mdifferentiableAt (by simp))
    have e₂ := mfderiv_comp v ((Hom.isLocalDiffeomorph g _).mdifferentiableAt (by simp))
      ((Hom.isLocalDiffeomorph h v).mdifferentiableAt (by simp))
    exact (DFunLike.congr_fun e₁ w).symm.trans (e.trans (DFunLike.congr_fun e₂ w))
  choose t ht using glue
  have hpres (U : ManifoldWithInclusions.{u} d) (f : U ⟶ M) (hf : S f) (u : U) :
      Orientation.map (Fin d) (TangentOrientation.derivEquiv (Hom.isLocalDiffeomorph f) u)
        (TangentOrientation.toFun (x f hf) u) = t (Hom.toFun f u) :=
    ht _ U f hf u rfl _ fun _ => rfl
  let o : TangentOrientation (𝓡 d) M d := ⟨t, fun m => by
    obtain ⟨N, g, hg, p, rfl⟩ := hS m
    refine TangentOrientation.exists_frame_of_isLocalDiffeomorphAt (Hom.isLocalDiffeomorph g p)
      (.of_forall fun n b b' hb => ?_) (TangentOrientation.exists_frame (x g hg) p)
    have hb' : b' = b.map (TangentOrientation.derivEquiv (Hom.isLocalDiffeomorph g) n) :=
      Basis.eq_of_apply_eq fun i => by
        rw [b.map_apply]
        exact hb i
    rw [hb', Basis.orientation_map, ← hpres, (Orientation.map (Fin d) _).injective.eq_iff]⟩
  refine ⟨o, fun U f hf => ?_, fun o' ho' => ?_⟩
  · exact ((TangentOrientation.isPreservedBy_iff_eq_pullback _ _ o).1
      ((TangentOrientation.isPreservedBy_iff_map_derivEquiv (Hom.isLocalDiffeomorph f) _ _).2
        (hpres U f hf))).symm
  · refine TangentOrientation.ext_toFun fun m => ?_
    obtain ⟨N, g, hg, p, rfl⟩ := hS m
    refine Eq.trans ?_ (hpres N g hg p)
    exact ((TangentOrientation.isPreservedBy_iff_map_derivEquiv (Hom.isLocalDiffeomorph g) _ _).1
      ((TangentOrientation.isPreservedBy_iff_eq_pullback _ _ o').2 (ho' g hg).symm) p).symm

/-- The oriented `d`-manifolds: the discrete categories on the sets of orientations form a stack for
the open-cover topology. -/
instance isStack_orientations :
    (orientations.{u} d ⋙ typeToCat.{u}).toPseudofunctor'.IsStack (grothendieckTopology d) :=
  Pseudofunctor.isStack_typeToCat_of_isSheaf isSheaf_orientations

end ManifoldWithInclusions
