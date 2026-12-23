import Canon.Geometry.Manifold.StructuredManifold.FamilySite

/-!
# Tangent vectors along the families of structured manifolds

The reduced projection of a family is a submersion of manifolds, and a vertical tangent vector at
the image of a point under a morphism of families is the image of a vertical tangent vector at
the point.
-/

open CategoryTheory Limits Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

open SmallSmoothManifoldCat.Sanity StructuredManifoldSite.Sanity

namespace StructuredSite

variable {S : StructuredSite}

/-- Evaluation of equal smooth maps. -/
theorem map_apply_eq {X Y : S.Obj} {f g : X ⟶ Y} (h : f = g) (x : S.reduction.obj X) :
    S.reduction.map f x = S.reduction.map g x := by
  rw [h]

/-- The slice through a point of the base of the reduction of a product. -/
def prodSlice (S : StructuredSite) (D : SmallSmoothManifoldCat) (U : S.Obj)
    (u : S.reduction.obj U) : D ⟶ S.reduction.obj (S.embedding.obj D ⨯ U) :=
  slice D (S.reduction.obj U) u ≫ (prodReduction S D U).inv

/-- The section through a point of the fibre of the reduction of a product. -/
def prodSection (S : StructuredSite) (D : SmallSmoothManifoldCat) (U : S.Obj) (a : D) :
    S.reduction.obj U ⟶ S.reduction.obj (S.embedding.obj D ⨯ U) :=
  (⟨fun u => (prodDiffeo D (S.reduction.obj U)).symm (a, u),
    (prodDiffeo D (S.reduction.obj U)).symm.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)⟩ : S.reduction.obj U ⟶ prodObj D (S.reduction.obj U)) ≫
    (prodReduction S D U).inv

/-- The coordinates of a point of a slice. -/
theorem prodHomeomorph_prodSlice (D : SmallSmoothManifoldCat) (U : S.Obj)
    (u : S.reduction.obj U) (a : D) :
    prodHomeomorph S D U (prodSlice S D U u a) = (a, u) := by
  have h : (prodReduction S D U).hom ((prodReduction S D U).inv (slice D _ u a)) =
      slice D _ u a :=
    congrArg (fun k : prodObj D (S.reduction.obj U) ⟶ prodObj D (S.reduction.obj U) =>
      k (slice D _ u a)) (prodReduction S D U).inv_hom_id
  exact (congrArg (prodDiffeo D _) h).trans ((prodDiffeo D _).apply_symm_apply (a, u))

/-- The coordinates of a point of a section. -/
theorem prodHomeomorph_prodSection (D : SmallSmoothManifoldCat) (U : S.Obj)
    (u : S.reduction.obj U) (a : D) :
    prodHomeomorph S D U (prodSection S D U a u) = (a, u) := by
  let z : prodObj D (S.reduction.obj U) := (prodDiffeo D (S.reduction.obj U)).symm (a, u)
  have h : (prodReduction S D U).hom ((prodReduction S D U).inv z) = z :=
    congrArg (fun k : prodObj D (S.reduction.obj U) ⟶ prodObj D (S.reduction.obj U) => k z)
      (prodReduction S D U).inv_hom_id
  exact (congrArg (prodDiffeo D _) h).trans ((prodDiffeo D _).apply_symm_apply (a, u))

/-- The projection of a point of a slice. -/
theorem map_snd_prodSlice (D : SmallSmoothManifoldCat) (U : S.Obj) (u : S.reduction.obj U)
    (a : D) : S.reduction.map prod.snd (prodSlice S D U u a) = u := by
  rw [← prodHomeomorph_snd, prodHomeomorph_prodSlice]

/-- A slice through the coordinates of a point passes through the point. -/
theorem prodSlice_coordinates (D : SmallSmoothManifoldCat) (U : S.Obj)
    (z : S.reduction.obj (S.embedding.obj D ⨯ U)) :
    prodSlice S D U (prodHomeomorph S D U z).2 (prodHomeomorph S D U z).1 = z :=
  (prodHomeomorph S D U).injective (prodHomeomorph_prodSlice D U _ _)

/-- The product with a map carries slices to slices. -/
theorem prodSlice_prod_map (D : SmallSmoothManifoldCat) {U V : S.Obj} (g : U ⟶ V)
    (u : S.reduction.obj U) :
    prodSlice S D U u ≫ S.reduction.map (prod.map (𝟙 (S.embedding.obj D)) g) =
      prodSlice S D V (S.reduction.map g u) := by
  refine ContMDiffMap.ext fun a => (prodHomeomorph S D V).injective ?_
  change prodHomeomorph S D V (S.reduction.map (prod.map (𝟙 _) g) (prodSlice S D U u a)) =
    prodHomeomorph S D V (prodSlice S D V (S.reduction.map g u) a)
  rw [prodHomeomorph_prodSlice]
  refine Prod.ext ?_ ?_
  · rw [prodHomeomorph_fst, ← map_comp_apply, prod.map_fst, Category.comp_id,
      ← prodHomeomorph_fst, prodHomeomorph_prodSlice]
  · rw [prodHomeomorph_snd, ← map_comp_apply, prod.map_snd, map_comp_apply, map_snd_prodSlice]

/-- A tangent vector that the projection of a reduced product kills is tangent to a slice. -/
theorem exists_mfderiv_prodSlice_eq (D : SmallSmoothManifoldCat) (U : S.Obj)
    (z : S.reduction.obj (S.embedding.obj D ⨯ U))
    (v : TangentSpace (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U)).dim) z)
    (hv : mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U)).dim)
      (𝓡 (S.reduction.obj U).dim) (S.reduction.map prod.snd) z v = 0) :
    ∃ w : TangentSpace (𝓡 D.dim) (prodHomeomorph S D U z).1,
      mfderiv (𝓡 D.dim) (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U)).dim)
        (prodSlice S D U (prodHomeomorph S D U z).2) (prodHomeomorph S D U z).1 w = v := by
  let E := prodReduction S D U
  let z' := E.hom z
  let v' := mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U)).dim)
    (𝓡 (prodObj D (S.reduction.obj U)).dim) E.hom z v
  let sn : prodObj D (S.reduction.obj U) ⟶ S.reduction.obj U := (prodFan D (S.reduction.obj U)).snd
  have hsnd : E.hom ≫ sn = S.reduction.map prod.snd :=
    ContMDiffMap.ext fun y => prodHomeomorph_snd D U y
  have hv' : mfderiv (𝓡 (prodObj D (S.reduction.obj U)).dim) (𝓡 (S.reduction.obj U).dim)
      (Prod.snd ∘ prodDiffeo D (S.reduction.obj U)) z' v' = 0 := by
    change mfderiv (𝓡 (prodObj D (S.reduction.obj U)).dim) (𝓡 (S.reduction.obj U).dim)
      sn (E.hom z) v' = 0
    rw [← mfderiv_hom_comp_apply E.hom sn z rfl, hsnd]
    exact hv
  obtain ⟨w, hw⟩ := exists_mfderiv_slice_eq D (S.reduction.obj U) z' v' hv'
  refine ⟨w, ?_⟩
  have hpt : slice D (S.reduction.obj U) (prodHomeomorph S D U z).2 (prodHomeomorph S D U z).1 =
      z' := (prodDiffeo D _).symm_apply_apply z'
  exact ((mfderiv_hom_comp_apply (slice D (S.reduction.obj U) (prodHomeomorph S D U z).2) E.inv _
    hpt w).trans (congrArg (mfderiv _ _ E.inv z') hw)).trans (mfderiv_inv_hom E z rfl v)

/-- The projection of a reduced product is a submersion. -/
theorem surjective_mfderiv_prod_snd (D : SmallSmoothManifoldCat) (U : S.Obj)
    (z : S.reduction.obj (S.embedding.obj D ⨯ U)) :
    Function.Surjective (mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U)).dim)
      (𝓡 (S.reduction.obj U).dim) (S.reduction.map prod.snd) z) := by
  intro v
  let σ := prodSection S D U (prodHomeomorph S D U z).1
  have hσz : σ (prodHomeomorph S D U z).2 = z :=
    (prodHomeomorph S D U).injective (prodHomeomorph_prodSection D U _ _)
  have hid : σ ≫ S.reduction.map prod.snd = 𝟙 _ := ContMDiffMap.ext fun u => by
    change S.reduction.map prod.snd (σ u) = u
    rw [← prodHomeomorph_snd, prodHomeomorph_prodSection]
  refine ⟨mfderiv (𝓡 (S.reduction.obj U).dim) (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U)).dim)
    σ (prodHomeomorph S D U z).2 v, ?_⟩
  refine (mfderiv_hom_comp_apply σ (S.reduction.map prod.snd) _ hσz _).symm.trans ?_
  rw [hid]
  exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 (S.reduction.obj U).dim) (x := (prodHomeomorph S D U z).2)) v

namespace FEmb

variable {d : ℕ}

/-- The reduced projection of a family is a submersion of manifolds. -/
theorem surjective_mfderiv_proj (X : S.FEmb d) (x : S.reduction.obj X.total) :
    Function.Surjective (mfderiv (𝓡 (S.reduction.obj X.total).dim)
      (𝓡 (S.reduction.obj X.base).dim) (S.reduction.map X.proj) x) := by
  obtain ⟨V, a, U, b, D, e, ha, ⟨c, rfl⟩, hb, -, -, hfac⟩ := X.isSubmersion x
  intro v
  let eb := (hb.2.2 (S.reduction.map (e.hom ≫ prod.snd) c)).mfderivToContinuousLinearEquiv
    smoothness_ne_zero
  have hpt : S.reduction.map b (S.reduction.map (e.hom ≫ prod.snd) c) =
      S.reduction.map X.proj (S.reduction.map a c) := by
    rw [← map_comp_apply, ← map_comp_apply, Category.assoc, hfac]
  obtain ⟨v₀, hv₀⟩ := eb.surjective v
  obtain ⟨w, hw⟩ := surjective_mfderiv_prod_snd D U (S.reduction.map e.hom c)
    (show TangentSpace (𝓡 (S.reduction.obj U).dim)
      (S.reduction.map prod.snd (S.reduction.map e.hom c)) from v₀)
  let w' : TangentSpace (𝓡 (S.reduction.obj V).dim) c :=
    mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U)).dim) (𝓡 (S.reduction.obj V).dim)
      (S.reduction.map e.inv) (S.reduction.map e.hom c) w
  have hw' : mfderiv (𝓡 (S.reduction.obj V).dim)
      (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U)).dim) (S.reduction.map e.hom) c w' = w :=
    mfderiv_inv_hom (S.reduction.mapIso e).symm (S.reduction.map e.hom c)
      (by
        change S.reduction.map e.inv (S.reduction.map e.hom c) = c
        rw [← map_comp_apply, e.hom_inv_id, map_id_apply]) w
  refine ⟨mfderiv (𝓡 (S.reduction.obj V).dim) (𝓡 (S.reduction.obj X.total).dim)
    (S.reduction.map a) c w', ?_⟩
  rw [← mfderiv_hom_comp_apply _ _ _ rfl, ← Functor.map_comp, hfac, Functor.map_comp,
    mfderiv_hom_comp_apply _ _ _ rfl, hw', Functor.map_comp,
    mfderiv_hom_comp_apply _ _ _ rfl, hw]
  exact (mfderiv_congr_pt _ (map_comp_apply e.hom prod.snd c).symm _).trans hv₀

/-- A vertical tangent vector at the image of a point under a morphism of families is the image
of a vertical tangent vector at that point. -/
theorem exists_vertical_lift {X Y : S.FEmb d} (φ : X ⟶ Y) (x : S.reduction.obj X.total)
    (v : TangentSpace (𝓡 (S.reduction.obj Y.total).dim) (S.reduction.map φ.total x))
    (hv : mfderiv (𝓡 (S.reduction.obj Y.total).dim) (𝓡 (S.reduction.obj Y.base).dim)
      (S.reduction.map Y.proj) (S.reduction.map φ.total x) v = 0) :
    ∃ u : TangentSpace (𝓡 (S.reduction.obj X.total).dim) x,
      mfderiv (𝓡 (S.reduction.obj X.total).dim) (𝓡 (S.reduction.obj X.base).dim)
        (S.reduction.map X.proj) x u = 0 ∧
      mfderiv (𝓡 (S.reduction.obj X.total).dim) (𝓡 (S.reduction.obj Y.total).dim)
        (S.reduction.map φ.total) x u = v := by
  -- a chart of the target at the image point
  obtain ⟨V, a, V₀, b, D, e, ha, hxa, hb, -, -, hfac⟩ :=
    Y.isSubmersion (S.reduction.map φ.total x)
  -- the parts of the base and of the total space over the chart
  obtain ⟨U₀, i, g₀, hi, hU₀, -⟩ := exists_isPullback_openEmbedding hb φ.base
  obtain ⟨L, j, k, -, hL, hjr⟩ := exists_isPullback_openEmbedding ha φ.total
  obtain ⟨l, rfl⟩ : x ∈ Set.range (S.reduction.map j) := hjr ▸ hxa
  have hkb : (k ≫ e.hom ≫ prod.snd) ≫ b = (j ≫ X.proj) ≫ φ.base := by
    rw [Category.assoc, Category.assoc, ← hfac, ← Category.assoc, hL.w, Category.assoc,
      Category.assoc, φ.isFiberwiseOpenEmbedding.1]
  let u₀ : L ⟶ U₀ := hU₀.lift (k ≫ e.hom ≫ prod.snd) (j ≫ X.proj) hkb
  let s : S.embedding.obj D ⨯ U₀ ⟶ Y.total := prod.map (𝟙 _) g₀ ≫ e.inv ≫ a
  have hst : s ≫ Y.proj = (prod.snd ≫ i) ≫ φ.base := by
    simp only [s, Category.assoc]
    rw [hfac, e.inv_hom_id_assoc, prod.map_snd_assoc, hU₀.w]
  obtain ⟨P, a', b', ha', hat, has, huniv⟩ :=
    φ.isFiberwiseOpenEmbedding.2 (prod.snd ≫ i) s hst
  let z : L ⟶ S.embedding.obj D ⨯ U₀ := prod.lift (k ≫ e.hom ≫ prod.fst) u₀
  have hzmap : z ≫ prod.map (𝟙 (S.embedding.obj D)) g₀ = k ≫ e.hom := by
    apply prod.hom_ext
    · simp only [z, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · simp only [z, Category.assoc, prod.map_snd, prod.lift_snd_assoc]
      exact hU₀.lift_fst _ _ _
  obtain ⟨m, hma, hmb⟩ := huniv z j
    (by rw [← Category.assoc, prod.lift_snd]; exact hU₀.lift_snd _ _ _)
    (by rw [← Category.assoc, hzmap, Category.assoc, e.hom_inv_id_assoc, hL.w])
  let p : S.reduction.obj P := S.reduction.map m l
  have hpa : S.reduction.map a' p = S.reduction.map z l := by rw [← map_comp_apply, hma]
  have hpb : S.reduction.map b' p = S.reduction.map j l := by rw [← map_comp_apply, hmb]
  -- the vector in the chart
  have hc : S.reduction.map a (S.reduction.map k l) = S.reduction.map φ.total (S.reduction.map j l) := by
    rw [← map_comp_apply, hL.w, map_comp_apply]
  let c := S.reduction.map k l
  let v₁ : TangentSpace (𝓡 (S.reduction.obj V).dim) c :=
    ((ha.2.2 c).mfderivToContinuousLinearEquiv smoothness_ne_zero).symm v
  have hv₁ : mfderiv (𝓡 (S.reduction.obj V).dim) (𝓡 (S.reduction.obj Y.total).dim)
      (S.reduction.map a) c v₁ = v :=
    ((ha.2.2 c).mfderivToContinuousLinearEquiv smoothness_ne_zero).apply_symm_apply v
  let v₂ := mfderiv (𝓡 (S.reduction.obj V).dim)
    (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ V₀)).dim) (S.reduction.map e.hom) c v₁
  have hv₂ : mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ V₀)).dim)
      (𝓡 (S.reduction.obj V₀).dim) (S.reduction.map prod.snd) (S.reduction.map e.hom c) v₂ = 0 := by
    refine ((hb.2.2 (S.reduction.map prod.snd (S.reduction.map e.hom c))
      ).mfderivToContinuousLinearEquiv smoothness_ne_zero).map_eq_zero_iff.1 ?_
    change mfderiv (𝓡 (S.reduction.obj V₀).dim) (𝓡 (S.reduction.obj Y.base).dim)
      (S.reduction.map b) (S.reduction.map prod.snd (S.reduction.map e.hom c))
      (mfderiv (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ V₀)).dim)
        (𝓡 (S.reduction.obj V₀).dim) (S.reduction.map prod.snd) (S.reduction.map e.hom c) v₂) = 0
    rw [← mfderiv_hom_comp_apply _ _ _ rfl, ← Functor.map_comp,
      ← mfderiv_hom_comp_apply _ _ _ rfl, ← Functor.map_comp, ← hfac, Functor.map_comp,
      mfderiv_hom_comp_apply _ _ _ hc, hv₁]
    exact hv
  obtain ⟨w, hw⟩ := exists_mfderiv_prodSlice_eq D V₀ (S.reduction.map e.hom c) v₂ hv₂
  -- the slice of the test object through the point
  let σ := prodSlice S D U₀ (S.reduction.map u₀ l)
  let δ := (prodHomeomorph S D V₀ (S.reduction.map e.hom c)).1
  have hu₀ : S.reduction.map g₀ (S.reduction.map u₀ l) =
      (prodHomeomorph S D V₀ (S.reduction.map e.hom c)).2 := by
    rw [prodHomeomorph_snd, ← map_comp_apply, ← map_comp_apply, ← map_comp_apply,
      hU₀.lift_fst]
  have hσ : σ δ = S.reduction.map a' p := by
    refine (prodHomeomorph S D U₀).injective ?_
    rw [prodHomeomorph_prodSlice, hpa]
    refine Prod.ext ?_ ?_
    · change (prodHomeomorph S D V₀ (S.reduction.map e.hom (S.reduction.map k l))).1 = _
      rw [prodHomeomorph_fst, prodHomeomorph_fst, ← map_comp_apply, ← map_comp_apply,
        ← map_comp_apply, prod.lift_fst]
    · rw [prodHomeomorph_snd, ← map_comp_apply, prod.lift_snd]
  have hσs : σ ≫ S.reduction.map s =
      prodSlice S D V₀ (prodHomeomorph S D V₀ (S.reduction.map e.hom c)).2 ≫
        S.reduction.map (e.inv ≫ a) := by
    rw [Functor.map_comp, ← Category.assoc, prodSlice_prod_map, hu₀]
  let vT : TangentSpace (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim)
      (S.reduction.map a' p) :=
    mfderiv (𝓡 D.dim) (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim) σ δ w
  let vP : TangentSpace (𝓡 (S.reduction.obj P).dim) p :=
    ((ha'.2.2 p).mfderivToContinuousLinearEquiv smoothness_ne_zero).symm vT
  have hvP : mfderiv (𝓡 (S.reduction.obj P).dim)
      (𝓡 (S.reduction.obj (S.embedding.obj D ⨯ U₀)).dim) (S.reduction.map a') p vP = vT :=
    ((ha'.2.2 p).mfderivToContinuousLinearEquiv smoothness_ne_zero).apply_symm_apply vT
  refine ⟨mfderiv (𝓡 (S.reduction.obj P).dim) (𝓡 (S.reduction.obj X.total).dim)
    (S.reduction.map b') p vP, ?_, ?_⟩
  · rw [← mfderiv_hom_comp_apply _ _ _ hpb, ← Functor.map_comp, ← hat, Functor.map_comp,
      mfderiv_hom_comp_apply _ _ _ rfl, hvP, ← mfderiv_hom_comp_apply σ _ δ hσ]
    have hconst : σ ≫ S.reduction.map (prod.snd ≫ i) =
        ContMDiffMap.const (S.reduction.map i (S.reduction.map u₀ l)) := ContMDiffMap.ext fun t => by
      change S.reduction.map (prod.snd ≫ i) (σ t) = S.reduction.map i (S.reduction.map u₀ l)
      rw [map_comp_apply, map_snd_prodSlice]
    rw [hconst]
    exact DFunLike.congr_fun (mfderiv_const (I := 𝓡 D.dim) (I' := 𝓡 (S.reduction.obj X.base).dim)
      (c := S.reduction.map i (S.reduction.map u₀ l))) w
  · rw [← mfderiv_hom_comp_apply _ _ _ hpb, ← Functor.map_comp, ← has, Functor.map_comp,
      mfderiv_hom_comp_apply _ _ _ rfl, hvP, ← mfderiv_hom_comp_apply σ _ δ hσ, hσs,
      mfderiv_hom_comp_apply _ _ _ (prodSlice_coordinates D V₀ _), hw, Functor.map_comp,
      mfderiv_hom_comp_apply _ _ _
        (show S.reduction.map e.inv (S.reduction.map e.hom c) = c by
          rw [← map_comp_apply, e.hom_inv_id, map_id_apply])]
    exact (congrArg _ (mfderiv_inv_hom (S.reduction.mapIso e) c rfl v₁)).trans hv₁

end FEmb

end StructuredSite

end Manifold

end
