/-
Vector fields read in a window of a decomposing surface.
-/
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Window

/-!
# Fields read in a window

The differential of a window identifies the tangent spaces over its range with `ℝ³`.  A field read
in this way is continuous, and a reading changed on a compact set of coordinates gives back a
continuous field, which is homologous to the first when the change is a homotopy without zeros
that keeps the boundary condition.

## Main definitions

* `Sutured.GoodSurface.Window.frame`: the differential of the window.
* `Sutured.GoodSurface.Window.read`: a vector read in the window.

## Main results

* `Sutured.GoodSurface.Window.exists_modify`: a field changed in a window, with the homotopy.
* `Sutured.GoodSurface.Window.continuous_write`: a section along a map changed in a window.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace Sutured.GoodSurface.Window

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} (W : Window S)

/-- The half-space has a point. -/
theorem nonempty_halfSpace : Nonempty (EuclideanHalfSpace 3) :=
  ⟨point 0 0 0⟩

/-- The differential of the window, as an isomorphism of `ℝ³`. -/
def frame (x : EuclideanHalfSpace 3) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡∂ 3) W.chart x
  (LinearEquiv.ofBijective (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (W.bijective_mfderiv x)).toContinuousLinearEquiv

theorem frame_apply (x : EuclideanHalfSpace 3) (a : EuclideanSpace ℝ (Fin 3)) :
    W.frame x a = mfderiv (𝓡∂ 3) (𝓡∂ 3) W.chart x a :=
  rfl

/-- The inverse of the window. -/
def coords (p : M) : EuclideanHalfSpace 3 :=
  haveI := nonempty_halfSpace
  invFun W.chart p

theorem coords_chart (x : EuclideanHalfSpace 3) : W.coords (W.chart x) = x :=
  haveI := nonempty_halfSpace
  leftInverse_invFun W.isOpenEmbedding.injective x

theorem chart_coords {p : M} (hp : p ∈ range W.chart) : W.chart (W.coords p) = p := by
  obtain ⟨x, rfl⟩ := hp
  rw [W.coords_chart]

theorem contMDiffOn_coords : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ W.coords (range W.chart) :=
  haveI := nonempty_halfSpace
  Manifold.contMDiffOn_invFun_of_isOpenEmbedding W.isOpenEmbedding W.contMDiff W.bijective_mfderiv

theorem continuousOn_coords : ContinuousOn W.coords (range W.chart) :=
  W.contMDiffOn_coords.continuousOn

/-- The vector `a` at the point `p` of the range, read in the window. -/
def read (p : M) (a : TangentSpace (𝓡∂ 3) p) : EuclideanSpace ℝ (Fin 3) :=
  (W.frame (W.coords p)).symm a

/-- The vector of the coordinates `a` at the point `p` of the range. -/
def write (p : M) (a : EuclideanSpace ℝ (Fin 3)) : TangentSpace (𝓡∂ 3) p :=
  (W.frame (W.coords p) a : EuclideanSpace ℝ (Fin 3))

@[simp]
theorem read_write (p : M) (a : EuclideanSpace ℝ (Fin 3)) : W.read p (W.write p a) = a :=
  (W.frame _).symm_apply_apply a

@[simp]
theorem write_read (p : M) (a : TangentSpace (𝓡∂ 3) p) : W.write p (W.read p a) = a :=
  (W.frame _).apply_symm_apply (a : EuclideanSpace ℝ (Fin 3))

theorem write_eq_zero_iff {p : M} {a : EuclideanSpace ℝ (Fin 3)} : W.write p a = 0 ↔ a = 0 :=
  (W.frame _).map_eq_zero_iff

/-- A continuous lift read in the window is continuous. -/
theorem continuousOn_read {X : Type*} [TopologicalSpace X] {p : X → M}
    {σ : ∀ a, TangentSpace (𝓡∂ 3) (p a)} {s : Set X}
    (hσ : ContinuousOn (fun a => (⟨p a, σ a⟩ : TangentBundle (𝓡∂ 3) M)) s)
    (hs : MapsTo p s (range W.chart)) : ContinuousOn (fun a => W.read (p a) (σ a)) s := by
  have ho : IsOpen (range W.chart) := W.isOpenEmbedding.isOpen_range
  have h := (W.contMDiffOn_coords.of_le (m := 1) (by norm_num)).continuousOn_tangentMapWithin le_rfl
    ho.uniqueMDiffOn
  refine ((tangentBundleModelSpaceHomeomorph (𝓡∂ 3)).continuous.snd.comp_continuousOn
    (h.comp hσ fun a ha => hs ha)).congr fun a ha => ?_
  show _ = mfderivWithin (𝓡∂ 3) (𝓡∂ 3) W.coords (range W.chart) (p a) (σ a)
  rw [mfderivWithin_of_isOpen ho (hs ha)]
  obtain ⟨x, hx⟩ := hs ha
  refine ((W.frame (W.coords (p a))).symm_apply_eq).2 ?_
  have hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) W.coords (p a) :=
    ((W.contMDiffOn_coords (p a) ⟨x, hx⟩).contMDiffAt (ho.mem_nhds ⟨x, hx⟩)).mdifferentiableAt
      (by simp)
  have he : W.chart ∘ W.coords =ᶠ[𝓝 (p a)] id := by
    filter_upwards [ho.mem_nhds ⟨x, hx⟩] with q hq using W.chart_coords hq
  have hc := mfderiv_comp (p a) (W.contMDiff.mdifferentiable (by simp) _) hd
  rw [he.mfderiv_eq, mfderiv_id] at hc
  exact DFunLike.congr_fun hc (σ a)

/-- Continuous coordinates give a continuous lift. -/
theorem continuousOn_write {X : Type*} [TopologicalSpace X] {p : X → M}
    {f : X → EuclideanSpace ℝ (Fin 3)} {s : Set X} (hp : ContinuousOn p s)
    (hs : MapsTo p s (range W.chart)) (hf : ContinuousOn f s) :
    ContinuousOn (fun a => (⟨p a, W.write (p a) (f a)⟩ : TangentBundle (𝓡∂ 3) M)) s := by
  have h := (W.contMDiff.of_le (m := 1) (by norm_num)).continuous_tangentMap le_rfl
  refine (h.comp_continuousOn (g := tangentMap (𝓡∂ 3) (𝓡∂ 3) W.chart)
    (f := fun a => (⟨W.coords (p a), f a⟩ : TangentBundle (𝓡∂ 3) (EuclideanHalfSpace 3)))
    (continuousOn_tangent_modelSpace_iff.2 ⟨W.continuousOn_coords.comp hp hs, hf⟩)).congr
    fun a ha => ?_
  have e : W.chart (W.coords (p a)) = p a := W.chart_coords (hs ha)
  exact Bundle.TotalSpace.ext e.symm HEq.rfl

open Classical in
/-- A section along `p` with the coordinates `f` over the range of the window. -/
def change {X : Type*} (p : X → M) (σ : ∀ a, TangentSpace (𝓡∂ 3) (p a))
    (f : X → EuclideanSpace ℝ (Fin 3)) (a : X) : TangentSpace (𝓡∂ 3) (p a) :=
  if p a ∈ range W.chart then W.write (p a) (f a) else σ a

theorem change_of_mem {X : Type*} {p : X → M} {σ : ∀ a, TangentSpace (𝓡∂ 3) (p a)}
    {f : X → EuclideanSpace ℝ (Fin 3)} {a : X} (h : p a ∈ range W.chart) :
    W.change p σ f a = W.write (p a) (f a) :=
  if_pos h

theorem change_of_read {X : Type*} {p : X → M} {σ : ∀ a, TangentSpace (𝓡∂ 3) (p a)}
    {f : X → EuclideanSpace ℝ (Fin 3)} {a : X}
    (h : p a ∈ range W.chart → f a = W.read (p a) (σ a)) : W.change p σ f a = σ a := by
  by_cases hp : p a ∈ range W.chart
  · rw [W.change_of_mem hp, h hp, W.write_read]
  · exact if_neg hp

/-- A section along a map changed over a compact set of coordinates is continuous. -/
theorem continuous_change {X : Type*} [TopologicalSpace X] {p : X → M}
    {σ : ∀ a, TangentSpace (𝓡∂ 3) (p a)} {f : X → EuclideanSpace ℝ (Fin 3)} (hp : Continuous p)
    (hσ : Continuous fun a => (⟨p a, σ a⟩ : TangentBundle (𝓡∂ 3) M))
    (hf : ContinuousOn f (p ⁻¹' range W.chart)) {K : Set (EuclideanHalfSpace 3)} (hK : IsCompact K)
    (hfK : ∀ a, p a ∈ range W.chart → W.coords (p a) ∉ K → f a = W.read (p a) (σ a)) :
    Continuous fun a => (⟨p a, W.change p σ f a⟩ : TangentBundle (𝓡∂ 3) M) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases ha : p a ∈ W.chart '' K
  · have ho : IsOpen (p ⁻¹' range W.chart) := W.isOpenEmbedding.isOpen_range.preimage hp
    have hmem := ho.mem_nhds (image_subset_range _ _ ha : p a ∈ range W.chart)
    refine ((W.continuousOn_write hp.continuousOn (fun _ h => h) hf).continuousAt
      hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with b hb
    rw [W.change_of_mem hb]
  · refine hσ.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [((hK.image W.isOpenEmbedding.continuous).isClosed.isOpen_compl.preimage
      hp).mem_nhds ha] with b hb
    rw [W.change_of_read fun h => hfK b h fun hk => hb ⟨_, hk, W.chart_coords h⟩]

/-- **A field changed in a window.**  A homotopy of readings, fixed outside a compact set, without
zeros and with the boundary condition, gives a homologous field. -/
theorem exists_modify {v : ∀ p : M, TangentSpace (𝓡∂ 3) p} (hv : γ.IsBoundaryCompatible v)
    (f : ℝ → EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) (hf : Continuous (uncurry f))
    (hf0 : ∀ x, f 0 x = W.read (W.chart x) (v (W.chart x)))
    {K : Set (EuclideanHalfSpace 3)} (hK : IsCompact K)
    (hfK : ∀ s, ∀ x ∉ K, f s x = W.read (W.chart x) (v (W.chart x)))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, f s x ≠ 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      γ.IsBoundaryVector (W.chart x) (W.write (W.chart x) (f s x))) :
    ∃ v' : ∀ p : M, TangentSpace (𝓡∂ 3) p, γ.IsBoundaryCompatible v' ∧
      γ.AreHomologousFields v v' ∧
      (∀ x, W.read (W.chart x) (v' (W.chart x)) = f 1 x) ∧
      ∀ p ∉ W.chart '' K, v' p = v p := by
  let F : ℝ → ∀ p : M, TangentSpace (𝓡∂ 3) p := fun s p =>
    W.change (fun q : M => q) v (fun q => f s (W.coords q)) p
  have hFc : Continuous fun q : ℝ × M => (⟨q.2, F q.1 q.2⟩ : TangentBundle (𝓡∂ 3) M) := by
    refine (W.continuous_change (σ := fun q : ℝ × M => v q.2)
      (f := fun q => f q.1 (W.coords q.2)) continuous_snd (hv.1.comp continuous_snd) ?_ hK
      fun q hq hk => ?_).congr fun q => ?_
    · exact hf.comp_continuousOn (continuousOn_fst.prodMk
        (W.continuousOn_coords.comp continuousOn_snd fun _ h => h))
    · rw [hfK _ _ hk]
      exact congrArg (fun p => W.read p (v p)) (W.chart_coords hq)
    · refine congrArg (Bundle.TotalSpace.mk q.2) ?_
      simp only [F, change]
  have hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, F s p ≠ 0 ∧ γ.IsBoundaryVector p (F s p) := by
    intro s hs p
    by_cases hp : p ∈ range W.chart
    · obtain ⟨x, rfl⟩ := hp
      simp only [F, W.change_of_mem (p := fun q : M => q) (mem_range_self x), W.coords_chart]
      exact ⟨fun h => hne s hs x (W.write_eq_zero_iff.1 h), hb s hs x⟩
    · have h : F s p = v p := W.change_of_read (p := fun q : M => q) fun h => absurd h hp
      rw [h]
      exact ⟨hv.2.1 p, hv.2.2.1 p⟩
  have hF0 : ∀ p, F 0 p = v p := fun p => W.change_of_read fun h => by
    rw [hf0, W.chart_coords h]
  refine ⟨F 1, ⟨hFc.comp (f := fun p : M => ((1 : ℝ), p)) (by fun_prop),
    fun p => (hF 1 ⟨zero_le_one, le_rfl⟩ p).1, fun p => (hF 1 ⟨zero_le_one, le_rfl⟩ p).2, hv.2.2.2⟩,
    fun _ _ => ⟨F, hFc.continuousOn, fun s hs p _ => hF s hs p, fun p _ => ⟨hF0 p, rfl⟩⟩,
    fun x => ?_, fun p hp => W.change_of_read fun h => ?_⟩
  · simp only [F, W.change_of_mem (p := fun q : M => q) (mem_range_self x), W.coords_chart,
      read_write]
  · rw [hfK 1 _ fun hk => hp ⟨_, hk, W.chart_coords h⟩, W.chart_coords h]

/-- At a boundary point the outward vectors are those of negative depth. -/
theorem isOutwardPointing_write_iff {x : EuclideanHalfSpace 3} (hx : x.1 0 = 0)
    (a : EuclideanSpace ℝ (Fin 3)) :
    Manifold.IsOutwardPointing (𝓡∂ 3) (W.chart x) (W.write (W.chart x) a) ↔ a 0 < 0 := by
  have hbx : (𝓡∂ 3).IsBoundaryPoint x := HalfSpace.mem_boundary_iff.2 hx
  have hd := W.contMDiff.mdifferentiable (by simp) x
  have e : ∀ b : EuclideanSpace ℝ (Fin 3),
      W.write (W.chart x) b = mfderiv (𝓡∂ 3) (𝓡∂ 3) W.chart x b := fun b => by
    show W.frame (W.coords (W.chart x)) b = _
    rw [W.coords_chart]
    rfl
  have hbp : (𝓡∂ 3).IsBoundaryPoint (W.chart x) := by
    by_contra h
    have hmem : W.chart x ∈ (𝓡∂ 3).boundary M := by
      rcases le_or_gt 1 (x.1 2) with h1 | h1
      · rw [γ.boundary_eq]
        exact Or.inl (Or.inl (Or.inl ((W.mem_rPlus_iff x).2 ⟨hx, h1⟩)))
      rcases le_or_gt (x.1 2) (-1) with h2 | h2
      · rw [γ.boundary_eq]
        exact Or.inl (Or.inl (Or.inr ((W.mem_rMinus_iff x).2 ⟨hx, h2⟩)))
      · obtain ⟨i, q, hq, he⟩ :=
          mem_iUnion.1 ((W.mem_annuli_iff x).2 ⟨hx, abs_le.2 ⟨h2.le, h1.le⟩⟩)
        exact he ▸ γ.collar_subset i (mem_range_self q)
    exact h hmem
  rw [e]
  have key : ∀ b : EuclideanSpace ℝ (Fin 3), b 0 < 0 →
      Manifold.IsOutwardPointing (𝓡∂ 3) (W.chart x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) W.chart x b) :=
    fun b hb => ((isOutwardPointing_iff_apply_zero_neg x b).2 ⟨hbx, hb⟩).map_mfderiv hd
      (W.bijective_mfderiv x) hbp
  refine ⟨fun h => ?_, key a⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).comp (W.frame x : EuclideanSpace ℝ (Fin 3) →L[ℝ] _)
  have hL : ∀ c : EuclideanSpace ℝ (Fin 3), c 0 < 0 → L c < 0 := fun c hc =>
    ((isOutwardPointing_iff_apply_zero_neg _ _).1 (key c hc)).2
  have hLa : L a < 0 := ((isOutwardPointing_iff_apply_zero_neg _ _).1 h).2
  by_contra hneg
  rw [not_lt] at hneg
  have h2 : ∀ ε > 0, L (-a + EuclideanSpace.single 0 (-ε)) < 0 := fun ε hε => by
    refine hL _ ?_
    simp
    linarith
  have hneg1 : L (EuclideanSpace.single 0 (-1 : ℝ)) < 0 := hL _ (by simp)
  have hsmul : ∀ ε : ℝ, EuclideanSpace.single (0 : Fin 3) (-ε) =
      ε • EuclideanSpace.single (0 : Fin 3) (-1 : ℝ) := fun ε => by
    ext i
    fin_cases i <;> simp
  obtain ⟨ε, hε, hlt⟩ : ∃ ε > 0, ε * -L (EuclideanSpace.single 0 (-1 : ℝ)) < -L a :=
    ⟨-L a / (2 * -L (EuclideanSpace.single 0 (-1 : ℝ))), div_pos (by linarith) (by linarith), by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith⟩
  have h3 := h2 ε hε
  rw [hsmul, map_add, map_neg, map_smul, smul_eq_mul] at h3
  nlinarith

end Sutured.GoodSurface.Window
