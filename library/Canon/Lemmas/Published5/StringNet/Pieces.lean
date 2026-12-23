import Canon.Lemmas.Published5.StringNet.Lift
import Canon.Lemmas.Published5.StringNet.Squeeze
import Canon.Published5.StringNet.Collars

/-!
# Piecewise-linear changes of the height

## Main definitions

* `Published5.StringNet.HasPieces`: functions on the line with finitely many affine pieces.
* `Published5.StringNet.minIso`, `maxIso`: the smaller and the larger one of two changes of the
  height.
* `Published5.StringNet.IsCollarChange`: changes of the height that can be made along collars.

## Main results

* `Published5.StringNet.isSurfaceEmbedding_heightMap`: such changes of the height are embeddings of
  the cylinder.
-/

open Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

namespace Published5.StringNet

/-- A function on the line with finitely many affine pieces, whose slopes satisfy a condition. -/
def HasPieces (P : ℝ → Prop) (f : ℝ → ℝ) : Prop :=
  ∃ A : Finset (ℝ × ℝ), (∀ p ∈ A, P p.1) ∧ ∀ y, ∃ p ∈ A, f y = p.1 * y + p.2

variable {P : ℝ → Prop} {f g : ℝ → ℝ}

theorem HasPieces.of_affine {α β : ℝ} (hα : P α) (h : ∀ y, f y = α * y + β) : HasPieces P f :=
  ⟨{(α, β)}, by simpa using hα, fun y => ⟨_, Finset.mem_singleton_self _, h y⟩⟩

/-- A function that is at every point one of two functions with finitely many pieces. -/
theorem HasPieces.of_or {e : ℝ → ℝ} (hf : HasPieces P f) (hg : HasPieces P g)
    (h : ∀ y, e y = f y ∨ e y = g y) : HasPieces P e := by
  classical
  obtain ⟨A, hA, hfA⟩ := hf
  obtain ⟨B, hB, hgB⟩ := hg
  refine ⟨A ∪ B, fun p hp => (Finset.mem_union.1 hp).elim (hA p) (hB p), fun y => ?_⟩
  rcases h y with h | h
  · obtain ⟨p, hp, e⟩ := hfA y
    exact ⟨p, Finset.mem_union_left _ hp, h.trans e⟩
  · obtain ⟨p, hp, e⟩ := hgB y
    exact ⟨p, Finset.mem_union_right _ hp, h.trans e⟩

theorem HasPieces.max (hf : HasPieces P f) (hg : HasPieces P g) :
    HasPieces P fun y => max (f y) (g y) :=
  hf.of_or hg fun _ => max_choice _ _

theorem HasPieces.min (hf : HasPieces P f) (hg : HasPieces P g) :
    HasPieces P fun y => min (f y) (g y) :=
  hf.of_or hg fun _ => min_choice _ _

theorem HasPieces.comp {Q R : ℝ → Prop} (hf : HasPieces P f) (hg : HasPieces Q g)
    (h : ∀ a b, P a → Q b → R (a * b)) : HasPieces R fun y => f (g y) := by
  classical
  obtain ⟨A, hA, hfA⟩ := hf
  obtain ⟨B, hB, hgB⟩ := hg
  refine ⟨Finset.image₂ (fun p q => (p.1 * q.1, p.1 * q.2 + p.2)) A B, fun r hr => ?_, fun y => ?_⟩
  · obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_image₂.1 hr
    exact h _ _ (hA p hp) (hB q hq)
  · obtain ⟨q, hq, e⟩ := hgB y
    obtain ⟨p, hp, e'⟩ := hfA (g y)
    exact ⟨_, Finset.mem_image₂_of_mem hp hq, e'.trans (by rw [e]; ring)⟩

/-- The smaller one of two changes of the height. -/
def minIso (f g : ℝ ≃o ℝ) : ℝ ≃o ℝ where
  toFun y := min (f y) (g y)
  invFun y := max (f.symm y) (g.symm y)
  left_inv y := by
    rcases le_total (f y) (g y) with h | h
    · simpa [h] using g.symm_apply_le.2 h
    · simpa [h] using f.symm_apply_le.2 h
  right_inv y := by
    rcases le_total (f.symm y) (g.symm y) with h | h
    · simpa [h] using f.symm_apply_le.1 h
    · simpa [h] using g.symm_apply_le.1 h
  map_rel_iff' {x y} := by
    have h : StrictMono fun y => min (f y) (g y) := fun x y h =>
      min_lt_min (f.strictMono h) (g.strictMono h)
    exact h.le_iff_le

/-- The larger one of two changes of the height. -/
def maxIso (f g : ℝ ≃o ℝ) : ℝ ≃o ℝ :=
  (minIso f.symm g.symm).symm

/-- An affine change of the height. -/
noncomputable def affineIso {α : ℝ} (hα : 0 < α) (β : ℝ) : ℝ ≃o ℝ :=
  (OrderIso.mulLeft₀ α hα).trans (OrderIso.addRight β)

theorem affineIso_apply {α : ℝ} (hα : 0 < α) (β y : ℝ) : affineIso hα β y = α * y + β :=
  rfl

theorem hasPieces_affineIso {α : ℝ} (hα : 0 < α) (β : ℝ) : HasPieces (0 < ·) (affineIso hα β) :=
  .of_affine hα (affineIso_apply hα β)

theorem hasPieces_refl : HasPieces (0 < ·) (OrderIso.refl ℝ) :=
  .of_affine (α := 1) (β := 0) one_pos fun y => by simp

/-- A map of the cylinder is an embedding of oriented surfaces if it lifts to a map of the plane
that is near every point one of finitely many affine maps of positive determinant. -/
theorem isSurfaceEmbedding_of_lift {φ : Cylinder → Cylinder} {F : ℂ → ℂ} (hφ : Continuous φ)
    (hi : Function.Injective φ) (hF : Continuous F) (h : ∀ z, φ (proj z) = proj (F z))
    (hs : ∀ z, ∃ u ∈ 𝓝 z, ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧
      ∀ w ∈ u, ∃ a ∈ A, F w = a w) : IsSurfaceEmbedding orientation orientation φ :=
  ⟨hφ, hi, isSignedAffineSelectionAt_of_lift hF h hs⟩

/-- **Piecewise-linear changes of the height are embeddings of the cylinder.** -/
theorem isSurfaceEmbedding_heightMap {f : ℝ ≃o ℝ} (hf : HasPieces (0 < ·) f) :
    IsSurfaceEmbedding orientation orientation (heightMap f) := by
  classical
  choose a hdet ha using exists_shear
  obtain ⟨A, hA, hfA⟩ := hf
  refine isSurfaceEmbedding_of_lift (F := fun z => ⟨z.re, f z.im⟩) (heightMap f).continuous
    (heightMap f).injective (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (f.continuous.comp Complex.continuous_im))) (fun _ => rfl)
    fun z => ⟨univ, univ_mem, A.image fun p => a p.1 0 p.2, fun b hb => ?_, fun w _ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
    exact (hdet _ _ _).symm ▸ hA p hp
  · obtain ⟨p, hp, h⟩ := hfA w.im
    refine ⟨_, Finset.mem_image_of_mem _ hp, ?_⟩
    rw [ha, h]
    exact Complex.ext rfl (by simp)

/-- A change of the height that can be made along collars: it is piecewise linear and moves nothing
above the height one. -/
structure IsCollarChange (f : ℝ ≃o ℝ) : Prop where
  /-- It is piecewise linear. -/
  hasPieces : HasPieces (0 < ·) f
  /-- Above the height one nothing moves. -/
  apply_of_le : ∀ y, 1 ≤ y → f y = y

theorem isCollarChange_squeezeUp : IsCollarChange squeezeUp where
  hasPieces := .max (.of_affine (α := 1) (β := 0) one_pos fun y => by ring)
    (.of_affine (α := 1 / 4) (β := 3 / 4) (by norm_num) fun y => by ring)
  apply_of_le y hy := max_eq_left (by linarith)

end Published5.StringNet
