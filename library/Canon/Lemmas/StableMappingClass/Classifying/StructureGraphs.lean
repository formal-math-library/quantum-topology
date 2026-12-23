/-
Graphs in infinite-dimensional space of structures of complex lines on embedded surfaces.
-/
import Canon.Lemmas.StableMappingClass.Classifying.BundleMaps
import Canon.Lemmas.StableMappingClass.Classifying.Padding

/-!
# Graphs of structures of complex lines on families of embedded surfaces

A family of embeddings of a surface in `ℝ^∞ × ℝ` and a field `T` of linear maps from the tangent
plane to `ℝ^∞` give the set of the triples of a point, an image of a tangent vector and the
corresponding vector in the line that is the image of `T`.  For a family of embeddings in a slab
these sets are the graphs of the bundle maps to the bundle of complex lines, and the continuity of
`T` can be read in any such family.

## Main definitions

* `StableMappingClass.Classifying.infDifferential φ`: the differential in `ℝ^∞ × ℝ`.
* `StableMappingClass.Classifying.structGraph φ T`: the graph.
* `StableMappingClass.Classifying.IsSlabEmbedding.frameHom hg T`: `T` on the planes of a family.

## Main results

* `StableMappingClass.Classifying.IsSlabEmbedding.exists_bundleGraph_eq_structGraph`
* `StableMappingClass.Classifying.IsSlabEmbedding.isStructuredFamily_structGraph`
-/

open Set Filter Topology Function Bundle HigherBord CobordismProgram
open CobordismProgram.TangentialFibre (vec)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n m k l : ℕ}

/-- The differential of a member of a family in `ℝ^∞ × ℝ`, by coordinates. -/
def infDifferential (φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ) (z : SlabBase S l)
    (u : EuclideanSpace ℝ (Fin 2)) : (ℕ → ℝ) × (Fin 1 → ℝ) :=
  (fun i => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun q => (φ q z.2).1 i) z.1.1 u,
    fun _ => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun q => (φ q z.2).2) z.1.1 u)

/-- The point of a member in the space of the graphs. -/
def graphPoint (φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ) (z : SlabBase S l) : TotalInf 1 l :=
  ((φ z.1.1 z.2).1, (fun _ => (φ z.1.1 z.2).2), z.2)

/-- The graph of a field of linear maps along a family. -/
def structGraph (φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ)
    (T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)) :
    Set (GraphInf ComplexModel ComplexFibre 1 l) :=
  {w | ∃ z u, w.1 = (graphPoint φ z, infDifferential φ z u) ∧
    w.2.proj.1.1 = LinearMap.range (T z) ∧ vec w.2.snd = T z u}

/-- Points of the bundle of complex lines with the same line and vector are equal. -/
theorem eq_of_vec_eq {q q' : TotalSpace ComplexModel ComplexFibre}
    (hl : q.proj.1.1 = q'.proj.1.1) (hv : vec q.snd = vec q'.snd) : q = q' := by
  obtain ⟨c, v⟩ := q
  obtain ⟨c', v'⟩ := q'
  obtain rfl : c = c' := Subtype.ext (Subtype.ext hl)
  exact congrArg (TotalSpace.mk c) (TangentialFibre.vec_injective hv)

/-- Pulling back graphs. -/
theorem preimage_map_structGraph (φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ)
    (T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ))
    (f : Fin (m + 1) → Fin (l + 1)) :
    GraphInf.map f ⁻¹' structGraph φ T =
      structGraph (fun p s => φ p (ExtSimplex.map f s))
        fun z => T (z.1, ExtSimplex.map f z.2) := by
  ext w
  constructor
  · rintro ⟨⟨p, s⟩, u, h, h'⟩
    have hs : ExtSimplex.map f w.1.1.2.2 = s := congrArg (fun x => x.1.2.2) h
    subst hs
    refine ⟨(p, w.1.1.2.2), u, Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_, h'⟩
    · exact congrArg (fun x => x.1.1) h
    · exact congrArg (fun x => x.1.2.1) h
    · exact congrArg (fun x => x.2) h
  · rintro ⟨⟨p, s⟩, u, h, h'⟩
    have hs : w.1.1.2.2 = s := congrArg (fun x => x.1.2.2) h
    subst hs
    refine ⟨(p, ExtSimplex.map f w.1.1.2.2), u, Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_, h'⟩
    · exact congrArg (fun x => x.1.1) h
    · exact congrArg (fun x => x.1.2.1) h
    · exact congrArg (fun x => x.2) h

variable {a b : ℝ} {g : S → ExtSimplex l → (Fin n → ℝ) × ℝ}
  {g' : S → ExtSimplex l → (Fin k → ℝ) × ℝ}
  {φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ}
  {T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)}

/-- The points of a family in a finite dimension. -/
theorem graphPoint_eq (hφ : ∀ p s, φ p s = toInfinity (g p s)) (z : SlabBase S l) :
    graphPoint φ z = (slabPoint g (z.1.1, z.2)).toInf := by
  simp only [graphPoint, hφ]
  rfl

/-- The differential of a family in a finite dimension. -/
theorem IsSlabEmbedding.infDifferential_eq (hg : IsSlabEmbedding a b g)
    (hφ : ∀ p s, φ p s = toInfinity (g p s)) (z : SlabBase S l) (u : EuclideanSpace ℝ (Fin 2)) :
    infDifferential φ z u =
      (extendZero n (slabDifferential g z u).1, (slabDifferential g z u).2) := by
  obtain ⟨G, hG, hGg⟩ := hg.smooth
  have hd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1) := by
    have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞ fun q => G (q, z.2.1) :=
      hG.comp (contMDiff_id.prodMk contMDiff_const)
    have h2 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1 := by
      simpa [hGg] using (h1.mdifferentiable (by simp)) z.1.1
    exact h2.hasMFDerivAt
  have hcoord : ∀ P : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun q => P (g q z.2)) z.1.1 u =
        P (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1 u) := fun P =>
    DFunLike.congr_fun (P.hasMFDerivAt.comp z.1.1 hd).mfderiv u
  have key : ∀ (F : S → ℝ) (P : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ), (∀ q, F q = P (g q z.2)) →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F z.1.1 u =
        P (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1 u) := fun F P h => by
    obtain rfl : F = fun q => P (g q z.2) := funext h
    exact hcoord P
  obtain rfl : φ = fun p s => toInfinity (g p s) := funext fun p => funext fun s => hφ p s
  simp only [infDifferential, toInfinity]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · by_cases hi : i < n
    · simp only [extendZero, dif_pos hi]
      exact key _ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨i, hi⟩).comp
        (ContinuousLinearMap.fst ℝ _ _)) fun q => dif_pos hi
    · simp only [extendZero, dif_neg hi]
      exact key _ 0 fun q => dif_neg hi
  · exact key _ (ContinuousLinearMap.snd ℝ _ _) fun q => rfl

/-- A vector of the graph is found at one point and from one tangent vector. -/
theorem eq_of_graphPoint_eq (hinj : ∀ s, Injective fun p => φ p s) {z z' : SlabBase S l}
    (h : graphPoint φ z = graphPoint φ z') : z = z' := by
  obtain ⟨⟨p, hp⟩, s⟩ := z
  obtain ⟨⟨p', hp'⟩, s'⟩ := z'
  obtain rfl : s = s' := congrArg (fun x => x.2.2) h
  obtain rfl : p = p' := hinj s (Prod.ext (congrArg (fun x => x.1) h)
    (congrFun (congrArg (fun x => x.2.1) h) 0))
  rfl

/-- The differential in `ℝ^∞ × ℝ` of a family in a slab is injective. -/
theorem IsSlabEmbedding.injective_infDifferential (hg : IsSlabEmbedding a b g)
    (hφ : ∀ p s, φ p s = toInfinity (g p s)) (z : SlabBase S l) :
    Injective (infDifferential φ z) := fun u v h => by
  rw [hg.infDifferential_eq hφ, hg.infDifferential_eq hφ] at h
  exact hg.injective_slabDifferential z
    (Prod.ext (extendZero_injective n (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- A field of linear maps from the tangent planes as one on the planes of a family. -/
def IsSlabEmbedding.frameHom (hg : IsSlabEmbedding a b g)
    (T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)) (z : SlabBase S l) :
    hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ) :=
  T z ∘ₗ (LinearEquiv.ofInjective (slabDifferential g z).toLinearMap
    (hg.injective_slabDifferential z)).symm.toLinearMap

/-- The value on the image of a tangent vector. -/
theorem IsSlabEmbedding.frameHom_apply (hg : IsSlabEmbedding a b g)
    (T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)) (z : SlabBase S l)
    (u : EuclideanSpace ℝ (Fin 2)) :
    hg.frameHom T z ⟨slabDifferential g z u, ⟨u, rfl⟩⟩ = T z u := by
  exact congrArg (T z) ((LinearEquiv.symm_apply_eq _).2 rfl)

/-- A structure on the planes of one family is one on those of another. -/
theorem IsSlabEmbedding.isStructure_frameHom (hg : IsSlabEmbedding a b g)
    (hg' : IsSlabEmbedding a b g') (h : hg'.field.IsStructure (hg'.frameHom T)) :
    hg.field.IsStructure (hg.frameHom T) := by
  have e : hg.frameHom T = fun z => hg'.frameHom T z ∘ₗ (hg.transport hg' z).toLinearMap := by
    refine funext fun z => LinearMap.ext fun v => ?_
    obtain ⟨v, u, rfl⟩ := v
    refine (hg.frameHom_apply T z u).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact (hg'.frameHom_apply T z u).symm.trans
      (congrArg (hg'.frameHom T z) (Subtype.ext (hg.transport_apply hg' z u).symm))
  rw [e]
  exact hg.isStructure_comp_transport hg' h

/-- The range on a plane is the range on the tangent plane. -/
theorem IsSlabEmbedding.range_frameHom (hg : IsSlabEmbedding a b g) (z : SlabBase S l) :
    LinearMap.range (hg.frameHom T z) = LinearMap.range (T z) :=
  LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)

variable [CompactSpace S] [T2Space S]

omit [T2Space S] in
/-- **A bundle map with the vectors of a structure has its graph.** -/
theorem IsSlabEmbedding.bundleGraph_eq_structGraph (hg : IsSlabEmbedding a b g)
    (hφ : ∀ p s, φ p s = toInfinity (g p s))
    {f : verticalBundle (slabCarrier g) → TotalSpace ComplexModel ComplexFibre}
    (hf : IsBundleMap ComplexModel (slabCarrier g) f)
    (hfT : ∀ x : hg.field.Point,
      vec (f (hg.bundleHomeomorph x)).snd = hg.frameHom T x.1.1 (hg.field.vector x)) :
    bundleGraph f = structGraph φ T := by
  have hline : ∀ x : hg.field.Point,
      (f (hg.bundleHomeomorph x)).proj.1.1 = LinearMap.range (T x.1.1) := by
    intro x
    obtain ⟨c, L, hL⟩ := hf.2 (hg.baseHomeomorph x.1.1)
    have hval : ∀ v : hg.field.plane x.1.1, f (hg.bundleHomeomorph (hg.field.point x.1.1 v)) =
        ⟨c, L (LinearEquiv.ofEq _ _ (hg.verticalSpace_slabPoint x.1.1).symm v)⟩ := fun v =>
      hL (LinearEquiv.ofEq _ _ (hg.verticalSpace_slabPoint x.1.1).symm v)
    rw [show (f (hg.bundleHomeomorph x)).proj = c from
      congrArg TotalSpace.proj (hval (hg.field.vector x)), ← hg.range_frameHom]
    ext w
    constructor
    · intro hw
      obtain ⟨v', hv'⟩ := L.surjective (⟨w, hw⟩ : ComplexFibre c)
      refine ⟨LinearEquiv.ofEq _ _ (hg.verticalSpace_slabPoint x.1.1) v', ?_⟩
      set v := LinearEquiv.ofEq _ _ (hg.verticalSpace_slabPoint x.1.1) v'
      exact (hfT (hg.field.point x.1.1 v)).symm.trans ((congrArg
        (fun q : TotalSpace ComplexModel ComplexFibre => vec q.snd) (hval v)).trans
          (congrArg (fun q : ComplexFibre c => vec q) hv'))
    · rintro ⟨v, rfl⟩
      have e := (hfT (hg.field.point x.1.1 v)).symm.trans
        (congrArg (fun q : TotalSpace ComplexModel ComplexFibre => vec q.snd) (hval v))
      exact (congrArg (· ∈ c.1.1) e).mpr (TangentialFibre.vec_mem
        (L (LinearEquiv.ofEq _ _ (hg.verticalSpace_slabPoint x.1.1).symm v)))
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hg.bundleHomeomorph.surjective y
    obtain ⟨u, hu⟩ := x.2
    refine ⟨x.1.1, u, Prod.ext (graphPoint_eq hφ x.1.1).symm ?_, hline x, ?_⟩
    · rw [hg.infDifferential_eq hφ x.1.1 u]
      exact congrArg (fun v : (Fin n → ℝ) × (Fin 1 → ℝ) => (extendZero n v.1, v.2)) hu.symm
    · exact (hfT x).trans ((congrArg (hg.frameHom T x.1.1) (Subtype.ext hu.symm)).trans
        (hg.frameHom_apply T x.1.1 u))
  · rintro ⟨z, u, h1, h2, h3⟩
    let x : hg.field.Point := ⟨(z, slabDifferential g z u), u, rfl⟩
    refine ⟨hg.bundleHomeomorph x, Prod.ext ?_ (eq_of_vec_eq ?_ ?_)⟩
    · rw [h1]
      exact Prod.ext (graphPoint_eq hφ z).symm (hg.infDifferential_eq hφ z u).symm
    · exact (hline x).trans h2.symm
    · exact ((hfT x).trans (hg.frameHom_apply T z u)).trans h3.symm

/-- **The graph of a bundle map is that of a structure.** -/
theorem IsSlabEmbedding.exists_bundleGraph_eq_structGraph (hg : IsSlabEmbedding a b g)
    (hφ : ∀ p s, φ p s = toInfinity (g p s))
    {f : verticalBundle (slabCarrier g) → TotalSpace ComplexModel ComplexFibre}
    (hf : IsBundleMap ComplexModel (slabCarrier g) f) :
    ∃ T, hg.field.IsStructure (hg.frameHom T) ∧ bundleGraph f = structGraph φ T := by
  obtain ⟨L, hL, hLf⟩ := hg.exists_isStructure_of_bundleMap hf
  let T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ) := fun z =>
    L z ∘ₗ (LinearEquiv.ofInjective (slabDifferential g z).toLinearMap
      (hg.injective_slabDifferential z)).toLinearMap
  have e : hg.frameHom T = L := funext fun z => LinearMap.ext fun v =>
    congrArg (L z) (LinearEquiv.apply_symm_apply _ v)
  exact ⟨T, e.symm ▸ hL, hg.bundleGraph_eq_structGraph hφ hf fun x => by rw [e]; exact (hLf x).symm⟩

omit [T2Space S] in
/-- **The graph of a structure is a structured family over the open slab.** -/
theorem IsSlabEmbedding.isStructuredFamily_structGraph (hg : IsSlabEmbedding a b g)
    (hφ : ∀ p s, φ p s = toInfinity (g p s)) (hT : hg.field.IsStructure (hg.frameHom T)) :
    IsStructuredFamily ComplexModel ComplexFibre 2 (timeSlab (fun _ : ExtSimplex l => a) fun _ => b)
      (structGraph φ T) := by
  obtain ⟨f, hf, hfT⟩ := hg.exists_bundleMap_of_isStructure hT
  exact IsStructuredFamily.of_isFamily (isFamily_slabCarrier hg) hf
    (hg.bundleGraph_eq_structGraph hφ hf hfT)

end StableMappingClass.Classifying
