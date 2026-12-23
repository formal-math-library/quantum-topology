/-
The surface of a closure of a sutured manifold.
-/
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.Surface.TypeBoundaryCollar
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.Surface.TypeNonseparatingCurve
import Canon.Lemmas.Sutured.SideSurface
import Canon.Sutured.Closure

/-!
# The surface of a closure

The surface `R̄` of a closure is glued from `R₊` and a copy of the auxiliary surface `T` along
circles, and likewise from `R₋`.  So `χ(R̄) = χ(R₊) + χ(T) = χ(R₋) + χ(T)`, and its genus is
`g(T) + (n - χ(R₊)) / 2` for `n` sutures, which is at least `2` for large `g(T)`.  If every
component of the boundary of `M` meets an annulus then `R̄` is connected, and it stays connected
without the copy of a curve of `T` with connected complement.

## Main results

* `Sutured.SuturedManifold.Closure.eulerCharacteristic_surface`: the Euler characteristic.
* `Sutured.SuturedManifold.Closure.eulerCharacteristic_rPlus_eq_rMinus`: `χ(R₊) = χ(R₋)`.
* `Sutured.SuturedManifold.Closure.genus_eq`, `two_le_genus`: the genus.
* `Sutured.SuturedManifold.Closure.isConnected_surface`: connectedness.
* `Sutured.SuturedManifold.Closure.hasNonseparatingCurve_of_isConnected_compl`: the curve.
* `Sutured.SuturedManifold.Closure.two_le_genus_and_hasNonseparatingCurve`: the two conditions
  for closures of balanced sutured manifolds with `T` of large genus.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold.Closure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {γ : SuturedManifold o}
  {oY : Manifold.Orientation I Y} (C : γ.Closure oY)

/-- The surface seen from the side `P` at height `τ`: the images of `P` and of `{τ} × T` make it
up, each injectively, and meet only in the edges. -/
structure IsFace (τ : Icc (-1 : ℝ) 1) (P : Set M) : Prop where
  isSide : γ.IsSide τ P
  injOn : InjOn C.inclM P
  injective : Injective fun y : C.T => C.inclT (τ, y)
  meet : ∀ x ∈ P, ∀ y, C.inclM x = C.inclT (τ, y) →
    ∃ i z, y = C.edge i z ∧ x = γ.collar i (z, (τ : ℝ))
  surface_eq : C.surface = C.inclM '' P ∪ range fun y : C.T => C.inclT (τ, y)

theorem image_inclT_height (τ : Icc (-1 : ℝ) 1) (V : Set C.T) :
    C.inclT '' {p | (p.1 : ℝ) = τ ∧ p.2 ∈ V} = (fun y : C.T => C.inclT (τ, y)) '' V := by
  ext w
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    obtain rfl : t = τ := Subtype.ext ht
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(τ, y), ⟨rfl, hy⟩, rfl⟩

theorem image_inclT_height_univ (τ : Icc (-1 : ℝ) 1) :
    C.inclT '' {p | (p.1 : ℝ) = τ} = range fun y : C.T => C.inclT (τ, y) := by
  simpa using C.image_inclT_height τ univ

/-- The top face. -/
theorem isFace_plus : C.IsFace ⟨1, by norm_num⟩ γ.rPlus := by
  have hsub : γ.rPlus ⊆ γ.rMinusᶜ := fun x hx => disjoint_left.1 γ.disjoint_rPlus_rMinus hx
  refine ⟨γ.isSide_rPlus, C.injOn_inclM_plus.mono hsub, fun y y' h => ?_,
    fun x hx y h => C.meet_plus x (hsub hx) _ (by norm_num) y h, ?_⟩
  · exact (Prod.ext_iff.1 (C.injOn_inclT_plus (by norm_num) (by norm_num) h)).2
  · rw [surface, ← C.image_inclT_height_univ]

/-- The bottom face. -/
theorem isFace_minus : C.IsFace ⟨-1, by norm_num⟩ γ.rMinus := by
  have hsub : γ.rMinus ⊆ γ.rPlusᶜ := fun x hx h => disjoint_left.1 γ.disjoint_rPlus_rMinus h hx
  refine ⟨γ.isSide_rMinus, C.injOn_inclM_minus.mono hsub, fun y y' h => ?_,
    fun x hx y h => C.meet_minus x (hsub hx) _ (by norm_num) y h, ?_⟩
  · exact (Prod.ext_iff.1 (C.injOn_inclT_minus (by norm_num) (by norm_num) h)).2
  · rw [surface, C.top_eq_bottom, ← C.image_inclT_height_univ]

variable {C} {τ : Icc (-1 : ℝ) 1} {P : Set M}

/-- The edge of a face is glued to the annulus at its height. -/
theorem IsFace.glue_edge (_hF : C.IsFace τ P) (i : Fin γ.numAnnuli) (z : Circle) :
    C.inclT (τ, C.edge i z) = C.inclM (γ.collar i (z, (τ : ℝ))) :=
  C.glue i z τ

/-- **The Euler characteristic of `R̄` from a face.** -/
theorem IsFace.eulerCharacteristic_eq [T2Space Y] (hF : C.IsFace τ P) :
    eulerCharacteristic C.surface =
      eulerCharacteristic P + (2 - 2 * C.genusT - γ.numAnnuli) := by
  have : CompactSpace C.T := C.isOfType.compactSpace
  have : T2Space C.T := C.isOfType.t2Space
  have : CompactSpace P := isCompact_iff_compactSpace.1 hF.isSide.isClosed.isCompact
  obtain ⟨c₁, hc₁, hc₁0⟩ := hF.isSide.exists_collar
  obtain ⟨c₂, hc₂, hc₂0⟩ := C.isOfType.exists_collar_of_boundary_eq C.edge C.edge_isEmbedding
    C.edge_disjoint C.boundary_eq
  obtain ⟨n₁, f₁⟩ := hF.isSide.exists_isHomologyFinite
  obtain ⟨⟨n₂, f₂⟩, hχ⟩ := C.isOfType.eulerCharacteristic_eq_of_compact
  obtain ⟨f, hf⟩ := eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := PUnit.{1}))
  obtain ⟨f₃, hχ₃⟩ :=
    (f.of_homeomorph (Homeomorph.prodPUnit Circle)).fin_prod γ.numAnnuli
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.prodPUnit Circle), hf, mul_zero] at hχ₃
  let j₁ : P → C.surface := fun x => ⟨C.inclM x, hF.surface_eq ▸ .inl (mem_image_of_mem _ x.2)⟩
  let j₂ : C.T → C.surface := fun y => ⟨C.inclT (τ, y), hF.surface_eq ▸ .inr (mem_range_self y)⟩
  have h := eulerCharacteristic_add_of_collars hc₁ hc₂ (j₁ := j₁) (j₂ := j₂)
    ((C.inclM.continuous.comp continuous_subtype_val).subtype_mk _)
    ((C.inclT.continuous.comp (by fun_prop)).subtype_mk _)
    (fun x x' h => Subtype.ext (hF.injOn x.2 x'.2 (congrArg Subtype.val h)))
    (fun y y' h => hF.injective (congrArg Subtype.val h)) ?_ (fun a b => ?_) f₁ f₂ f₃
  · rw [hχ₃, add_zero] at h
    rw [h, hχ]
  · refine eq_univ_of_forall fun w => ?_
    rcases hF.surface_eq.subset w.2 with ⟨x, hx, hxw⟩ | ⟨y, hy⟩
    · exact .inl ⟨⟨x, hx⟩, Subtype.ext hxw⟩
    · exact .inr ⟨y, Subtype.ext hy⟩
  · constructor
    · intro h
      obtain ⟨i, z, hy, hx⟩ := hF.meet a a.2 b (congrArg Subtype.val h)
      exact ⟨(i, z), Subtype.ext (hx.trans (hc₁0 i z).symm), hy.trans (hc₂0 i z).symm⟩
    · rintro ⟨⟨i, z⟩, rfl, rfl⟩
      apply Subtype.ext
      show C.inclM _ = C.inclT _
      rw [hc₁0, hc₂0, hF.glue_edge]

/-- The union of the image of a side and a connected part of a copy of `T` containing all edges
is connected. -/
theorem IsFace.isConnected_union (hF : C.IsFace τ P)
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {V : Set C.T} (hV : IsConnected V) (hedge : ∀ i z, C.edge i z ∈ V) :
    IsConnected (C.inclM '' P ∪ (fun y : C.T => C.inclT (τ, y)) '' V) := by
  set B := (fun y : C.T => C.inclT (τ, y)) '' V
  have hB : IsConnected B :=
    hV.image _ (C.inclT.continuous.comp (by fun_prop)).continuousOn
  obtain ⟨b, hbB⟩ := hB.nonempty
  refine ⟨⟨b, .inr hbB⟩, isPreconnected_of_forall b fun w hw => ?_⟩
  rcases hw with ⟨x, hx, rfl⟩ | hw
  · obtain ⟨i, z, hK⟩ := hF.isSide.exists_collar_mem_connectedComponentIn hb hx
    refine ⟨C.inclM '' connectedComponentIn P x ∪ B,
      union_subset_union (image_mono (connectedComponentIn_subset P x)) subset_rfl, .inr hbB,
      .inl (mem_image_of_mem _ (mem_connectedComponentIn hx)),
      IsPreconnected.union' ⟨_, mem_image_of_mem _ hK, ?_⟩
        (isPreconnected_connectedComponentIn.image _ C.inclM.continuous.continuousOn)
        hB.isPreconnected⟩
    exact ⟨C.edge i z, hedge i z, C.glue i z τ⟩
  · exact ⟨B, subset_union_right, hbB, hw, hB.isPreconnected⟩

/-- `R̄` without the copy at height `τ` of a circle off the edges. -/
theorem IsFace.surface_diff (hF : C.IsFace τ P) {V : Set C.T}
    (hV : Disjoint V (TopManifold.boundary 2 C.T)) :
    C.surface \ C.inclT '' {p | (p.1 : ℝ) = τ ∧ p.2 ∈ V} =
      C.inclM '' P ∪ (fun y : C.T => C.inclT (τ, y)) '' Vᶜ := by
  rw [C.image_inclT_height, hF.surface_eq, union_sdiff_distrib,
    ← image_univ (f := fun y : C.T => C.inclT (τ, y)), ← image_sdiff hF.injective,
    ← compl_eq_univ_sdiff]
  congr 1
  refine sdiff_eq_left.2 (disjoint_left.2 ?_)
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨i, z, rfl, -⟩ := hF.meet x hx y hxy.symm
  exact disjoint_left.1 hV hy (C.boundary_eq ▸ mem_iUnion.2 ⟨i, mem_range_self z⟩)

variable (C)

/-- **The Euler characteristic of `R̄`** is that of `R₊` and that of `T` together. -/
theorem eulerCharacteristic_surface [T2Space Y] :
    eulerCharacteristic C.surface =
      eulerCharacteristic γ.rPlus + (2 - 2 * C.genusT - γ.numAnnuli) :=
  C.isFace_plus.eulerCharacteristic_eq

/-- A sutured manifold with a closure has `χ(R₊) = χ(R₋)`. -/
theorem eulerCharacteristic_rPlus_eq_rMinus [T2Space Y] (C : γ.Closure oY) :
    eulerCharacteristic γ.rPlus = eulerCharacteristic γ.rMinus := by
  have h := C.isFace_minus.eulerCharacteristic_eq
  rw [C.eulerCharacteristic_surface] at h
  linarith

/-- **The genus of `R̄`.** -/
theorem genus_eq [T2Space Y] :
    C.genus = C.genusT - (eulerCharacteristic γ.rPlus - γ.numAnnuli) / 2 := by
  rw [genus, eulerCharacteristic_surface]
  omega

/-- Condition (C1) holds for `T` of large genus. -/
theorem two_le_genus [T2Space Y] (h : eulerCharacteristic γ.rPlus + 4 ≤ 2 * (C.genusT : ℤ) + γ.numAnnuli) :
    2 ≤ C.genus := by
  rw [genus_eq]
  omega

/-- The surface `R̄` is compact. -/
theorem isCompact_surface : IsCompact C.surface := by
  have : CompactSpace C.T := C.isOfType.compactSpace
  rw [C.isFace_plus.surface_eq]
  exact (γ.isClosed_rPlus.isCompact.image C.inclM.continuous).union
    (isCompact_range (C.inclT.continuous.comp (by fun_prop)))

/-- **`R̄` is connected** if every component of the boundary of `M` meets an annulus, as it does
when `(M, γ)` is balanced. -/
theorem isConnected_surface
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) :
    IsConnected C.surface := by
  have : ConnectedSpace C.T := C.isOfType.connectedSpace
  rw [C.isFace_plus.surface_eq, ← image_univ (f := fun y : C.T => C.inclT (_, y))]
  exact C.isFace_plus.isConnected_union hb isConnected_univ fun _ _ => mem_univ _

/-- **Condition (C2)** follows from a circle in the interior of `T` with connected complement,
if every component of the boundary of `M` meets an annulus. -/
theorem hasNonseparatingCurve_of_isConnected_compl
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (c : C(Circle, C.T)) (hc : IsEmbedding c)
    (hd : Disjoint (range c) (TopManifold.boundary 2 C.T)) (hT : IsConnected (range c)ᶜ) :
    C.HasNonseparatingCurve := by
  have hedge : ∀ i z, C.edge i z ∈ (range c)ᶜ := fun i z h =>
    disjoint_left.1 hd h (C.boundary_eq ▸ mem_iUnion.2 ⟨i, mem_range_self z⟩)
  refine ⟨c, hc, hd, ?_, ?_⟩
  · rw [C.isFace_plus.surface_diff hd]
    exact C.isFace_plus.isConnected_union hb hT hedge
  · rw [C.isFace_minus.surface_diff hd]
    exact C.isFace_minus.isConnected_union hb hT hedge

/-- **Both conditions hold for large genus.**  A closure of a balanced sutured manifold with
`T` of genus at least `1` and `χ(R₊) + 4 ≤ 2 g(T) + n` has `R̄` of genus at least `2` and the
non-separating curve. -/
theorem two_le_genus_and_hasNonseparatingCurve [T2Space Y] (hγ : γ.IsBalanced)
    (h₁ : 1 ≤ C.genusT)
    (h₂ : eulerCharacteristic γ.rPlus + 4 ≤ 2 * (C.genusT : ℤ) + γ.numAnnuli) :
    2 ≤ C.genus ∧ C.HasNonseparatingCurve := by
  obtain ⟨c, hc, hd, hT⟩ := C.isOfType.exists_isEmbedding_isConnected_compl h₁
  exact ⟨C.two_le_genus h₂, C.hasNonseparatingCurve_of_isConnected_compl hγ.2.2 c hc hd hT⟩

end Sutured.SuturedManifold.Closure
