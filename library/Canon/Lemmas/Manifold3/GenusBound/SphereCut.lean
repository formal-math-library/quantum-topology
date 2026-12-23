/-
Cutting a closed three-manifold along one or two spheres in a unitary theory.
-/
import Canon.Lemmas.Bordism.UnitaryTQFT3.RegionNorm
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.ProdSum
import Canon.Manifold.Orientation.Sphere

/-!
# Cuts along spheres

When the space of the two-sphere is one-dimensional, the number of a manifold cut along one
sphere, or along two spheres, is the product of the norms of the two sides.  The maps of the
collars may be moved by affine maps of the line.

## Main results

* `Manifold3.GenusBound.exists_hasRegionNorm_sphere`: a cut along one sphere.
* `Manifold3.GenusBound.exists_hasRegionNorm_two_spheres`: a cut along two spheres.
* `Manifold3.GenusBound.preservesAt_comp_affine`: moving a collar along the line.
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB Manifold

noncomputable section

namespace Manifold3.GenusBound

/-- The points of the unit sphere. -/
private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- The model of a product of the line and a surface. -/
private abbrev IB := ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)
/-- The oriented two-sphere. -/
private abbrev S2o : ClosedOrientedManifold 2 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

/-- An affine map of the line with non-zero slope is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_affine {a : ℝ} (ha : a ≠ 0) (b t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => a * s + b) t := by
  have hd : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun s => ((contDiff_const.mul contDiff_id).add
      contDiff_const).contDiffAt.contMDiffAt) ?_
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]
  change Bijective fun u : ℝ => u * a
  exact ⟨mul_left_injective₀ ha, fun u => ⟨u / a, div_mul_cancel₀ u ha⟩⟩

/-- An increasing affine map of the line preserves its orientation and a decreasing one reverses
it. -/
theorem preservesAt_affine (a b t : ℝ) :
    (0 < a → lineOrientation.PreservesAt lineOrientation (fun s : ℝ => a * s + b) t) ∧
      (a < 0 → lineOrientation.PreservesAt (-lineOrientation) (fun s : ℝ => a * s + b) t) := by
  have hd : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hn : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => a * s + b) t
        ((Basis.singleton (Fin 1) ℝ) i)) = a := by
    rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]
    change (Basis.singleton (Fin 1) ℝ).det
      (fun i : Fin 1 => (Basis.singleton (Fin 1) ℝ i : ℝ) * a) = a
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    simp
  exact ⟨fun ha => Orientation.preservesAt_of_basis_det_pos hn hn (Basis.singleton (Fin 1) ℝ)
      (Basis.singleton (Fin 1) ℝ) rfl rfl (hdet.symm ▸ ha),
    fun ha => Orientation.preservesAt_neg_of_basis_det_neg hn hn (Basis.singleton (Fin 1) ℝ)
      (Basis.singleton (Fin 1) ℝ) rfl rfl (hdet.symm ▸ ha)⟩

variable {M : ClosedOrientedManifold 3} {L : ClosedOrientedManifold 2}

/-- A collar moved along the line by an affine map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_comp_affine {f : ℝ × L.carrier → M.carrier} {a b : ℝ} (ha : a ≠ 0)
    {p : ℝ × L.carrier} (hf : IsLocalDiffeomorphAt IB (𝓡 3) ∞ f (a * p.1 + b, p.2)) :
    IsLocalDiffeomorphAt IB (𝓡 3) ∞ (fun q => f (a * q.1 + b, q.2)) p :=
  IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
    ((isLocalDiffeomorphAt_affine ha b p.1).prodMap
      ((Diffeomorph.refl (𝓡 2) L.carrier ∞).isLocalDiffeomorph p.2)) hf

/-- A collar which preserves orientation, moved along the line by an increasing affine map, still
does; moved by a decreasing one it does for the opposite orientation of the surface. -/
theorem preservesAt_comp_affine {f : ℝ × L.carrier → M.carrier} {a b : ℝ}
    {p : ℝ × L.carrier} (hf : IsLocalDiffeomorphAt IB (𝓡 3) ∞ f (a * p.1 + b, p.2))
    (ho : (lineOrientation.prod L.orientation).PreservesAt M.orientation f (a * p.1 + b, p.2)) :
    (0 < a → (lineOrientation.prod L.orientation).PreservesAt M.orientation
        (fun q => f (a * q.1 + b, q.2)) p) ∧
      (a < 0 → (lineOrientation.prod (-L.orientation)).PreservesAt M.orientation
        (fun q => f (a * q.1 + b, q.2)) p) := by
  have hA : a ≠ 0 → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => a * s + b) p.1 := fun ha =>
    (isLocalDiffeomorphAt_affine ha b p.1).mdifferentiableAt (by simp)
  constructor <;> intro ha
  · exact Orientation.PreservesAt.comp (g := f) (f := Prod.map (fun s : ℝ => a * s + b) id) ho
      (((preservesAt_affine a b p.1).1 ha).prodMap (Orientation.preservesAt_id _ _)
        (hA ha.ne') mdifferentiableAt_id) (hf.mdifferentiableAt (by simp))
      ((hA ha.ne').prodMap mdifferentiableAt_id)
  · have h1 := ((preservesAt_affine a b p.1).2 ha).prodMap
      (Orientation.preservesAt_id (-L.orientation) p.2) (hA ha.ne) mdifferentiableAt_id
    rw [Orientation.neg_prod_neg] at h1
    exact Orientation.PreservesAt.comp (g := f) (f := Prod.map (fun s : ℝ => a * s + b) id) ho
      h1 (hf.mdifferentiableAt (by simp)) ((hA ha.ne).prodMap mdifferentiableAt_id)

variable (Z : ClosedGluingTheory) {P Q : Set M.carrier}

/-- **A cut along one sphere**: the number is the product of the norms of the two sides. -/
theorem exists_hasRegionNorm_sphere (hS2 : finrank ℂ (Z.H S2o) = 1) (f : ℝ × S2 → M.carrier)
    {δ : ℝ} (hδ : 0 < δ) (hf : ∀ p, |p.1| < δ → IsLocalDiffeomorphAt IB (𝓡 3) ∞ f p)
    (hinj : InjOn f {p | |p.1| < δ})
    (ho : ∀ p, |p.1| < δ →
      (lineOrientation.prod (sphereOrientation 2)).PreservesAt M.orientation f p)
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ)
    (hfP : ∀ p, |p.1| < δ → (f p ∈ P ↔ p.1 ≤ 0)) (hfQ : ∀ p, |p.1| < δ → (f p ∈ Q ↔ 0 ≤ p.1))
    (hmeet : P ∩ Q ⊆ f '' {p | p.1 = 0}) :
    ∃ a b : ℝ, Z.HasRegionNorm M P a ∧ Z.HasRegionNorm M Q b ∧ ‖Z.closedValue M‖ = a * b := by
  obtain ⟨a, b, ha, hb, -, heq⟩ := ClosedGluingTheory.exists_hasRegionNorm_of_cut S2o f hδ hf hinj
    ho hP hQ hPQ hfP hfQ hmeet
  exact ⟨a, b, ha, hb, heq hS2.le⟩

/-- **A cut along two spheres**, at the upper one of which the heights grow out of `P` and at the
lower one into `P`: the number is the product of the norms of the two sides. -/
theorem exists_hasRegionNorm_two_spheres (hS2 : finrank ℂ (Z.H S2o) = 1)
    (fb fa : ℝ × S2 → M.carrier) {δ : ℝ} (hδ : 0 < δ)
    (hfb : ∀ p, |p.1| < δ → IsLocalDiffeomorphAt IB (𝓡 3) ∞ fb p)
    (hfa : ∀ p, |p.1| < δ → IsLocalDiffeomorphAt IB (𝓡 3) ∞ fa p)
    (hob : ∀ p, |p.1| < δ →
      (lineOrientation.prod (sphereOrientation 2)).PreservesAt M.orientation fb p)
    (hoa : ∀ p, |p.1| < δ →
      (lineOrientation.prod (sphereOrientation 2)).PreservesAt M.orientation fa p)
    (hinjb : InjOn fb {p | |p.1| < δ}) (hinja : InjOn fa {p | |p.1| < δ})
    (hdisj : ∀ p q, |p.1| < δ → |q.1| < δ → fb p ≠ fa q)
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ)
    (hbP : ∀ p, |p.1| < δ → (fb p ∈ P ↔ p.1 ≤ 0)) (hbQ : ∀ p, |p.1| < δ → (fb p ∈ Q ↔ 0 ≤ p.1))
    (haP : ∀ p, |p.1| < δ → (fa p ∈ P ↔ 0 ≤ p.1)) (haQ : ∀ p, |p.1| < δ → (fa p ∈ Q ↔ p.1 ≤ 0))
    (hmeet : P ∩ Q ⊆ fb '' {p | p.1 = 0} ∪ fa '' {p | p.1 = 0}) :
    ∃ a b : ℝ, Z.HasRegionNorm M P a ∧ Z.HasRegionNorm M Q b ∧ ‖Z.closedValue M‖ = a * b := by
  let L₂ : ClosedOrientedManifold 2 := (S2o).sum (ClosedOrientedManifold.reverse S2o)
  let β : ℝ × (S2 ⊕ S2) → M.carrier :=
    fun p => Sum.elim (fun z => fb (p.1, z)) (fun z => fa (-1 * p.1 + 0, z)) p.2
  have habs : ∀ r : ℝ, |-1 * r + 0| = |r| := fun r => by simp
  have hretl : ∀ (r : ℝ) (z : S2), IsLocalDiffeomorphAt IB (𝓡 3) ∞ β (r, Sum.inl z) ↔
      IsLocalDiffeomorphAt IB (𝓡 3) ∞ fb (r, z) := fun r z => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph r).prodMap
          (isLocalDiffeomorphAt_inl (M' := S2) z)) h
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
          (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph r).prodMap
            (isLocalDiffeomorphAt_sumElim_id_const (M' := S2) z z)) h) ?_
      filter_upwards [(isOpen_range_inl.preimage continuous_snd).mem_nhds
        (show ((r, Sum.inl z) : ℝ × (S2 ⊕ S2)).2 ∈ range Sum.inl from mem_range_self z)]
      rintro ⟨s, _⟩ ⟨y, rfl⟩
      rfl
  have hretr : ∀ (r : ℝ) (z : S2),
      IsLocalDiffeomorphAt IB (𝓡 3) ∞ (fun q : ℝ × S2 => fa (-1 * q.1 + 0, q.2)) (r, z) →
      IsLocalDiffeomorphAt IB (𝓡 3) ∞ β (r, Sum.inr z) := fun r z h => by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph r).prodMap
          (isLocalDiffeomorphAt_sumElim_const_id (M := S2) z z)) h) ?_
    filter_upwards [(isOpen_range_inr.preimage continuous_snd).mem_nhds
      (show ((r, Sum.inr z) : ℝ × (S2 ⊕ S2)).2 ∈ range Sum.inr from mem_range_self z)]
    rintro ⟨s, _⟩ ⟨y, rfl⟩
    rfl
  have hβd : ∀ p : ℝ × L₂.carrier, |p.1| < δ → IsLocalDiffeomorphAt IB (𝓡 3) ∞ β p := by
    rintro ⟨r, z | z⟩ hr
    · exact (hretl r z).2 (hfb (r, z) hr)
    · exact hretr r z (isLocalDiffeomorphAt_comp_affine (L := S2o) (f := fa) (by norm_num)
        (p := (r, z)) (hfa _ ((habs r).trans_lt hr)))
  have hβo : ∀ p : ℝ × L₂.carrier, |p.1| < δ →
      (lineOrientation.prod L₂.orientation).PreservesAt M.orientation β p := by
    rintro ⟨r, z | z⟩ hr
    · obtain ⟨A, hA, h'⟩ := hob (r, z) hr
      exact ⟨A, fun v => (hA v).trans (DFunLike.congr_fun (mfderiv_comp_prodMap_id_inl (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (I₂ := 𝓡 3) β r z) v), h'⟩
    · have hr' : |(-1 * r + 0 : ℝ)| < δ := (habs r).trans_lt hr
      obtain ⟨A, hA, h'⟩ := (preservesAt_comp_affine (L := S2o) (f := fa) (p := (r, z))
        (hfa _ hr') (hoa _ hr')).2 (by norm_num)
      exact ⟨A, fun v => (hA v).trans (DFunLike.congr_fun (mfderiv_comp_prodMap_id_inr (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (I₂ := 𝓡 3) β r z) v), h'⟩
  have hβinj : InjOn β {p : ℝ × L₂.carrier | |p.1| < δ} := by
    rintro ⟨r, z | z⟩ hr ⟨r', z' | z'⟩ hr' h
    · have h1 := hinjb (x₁ := (r, z)) hr (x₂ := (r', z')) hr' h
      rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
    · exact absurd h (hdisj (r, z) _ hr ((habs r').trans_lt hr'))
    · exact absurd h.symm (hdisj (r', z') _ hr' ((habs r).trans_lt hr))
    · have h1 := hinja (x₁ := (-1 * r + 0, z)) ((habs r).trans_lt hr)
        (x₂ := (-1 * r' + 0, z')) ((habs r').trans_lt hr') h
      rw [(Prod.mk.inj h1).2, show r = r' by linarith [(Prod.mk.inj h1).1]]
  obtain ⟨a, b, ha, hb, -, heq⟩ := ClosedGluingTheory.exists_hasRegionNorm_of_cut (Z := Z) L₂ β hδ
    hβd hβinj hβo hP hQ hPQ
    (by
      rintro ⟨r, z | z⟩ hr
      · exact hbP (r, z) hr
      · refine (haP _ ((habs r).trans_lt hr)).trans ?_
        change 0 ≤ -1 * r + 0 ↔ r ≤ 0
        constructor <;> intro <;> linarith)
    (by
      rintro ⟨r, z | z⟩ hr
      · exact hbQ (r, z) hr
      · refine (haQ _ ((habs r).trans_lt hr)).trans ?_
        change -1 * r + 0 ≤ 0 ↔ 0 ≤ r
        constructor <;> intro <;> linarith)
    (fun x hx => by
      rcases hmeet hx with ⟨⟨r, z⟩, hr, rfl⟩ | ⟨⟨r, z⟩, hr, rfl⟩
      · exact ⟨(r, Sum.inl z), hr, rfl⟩
      · refine ⟨(r, Sum.inr z), hr, ?_⟩
        have hr0 : r = 0 := hr
        subst hr0
        change fa (-1 * 0 + 0, z) = fa (0, z)
        simp)
  refine ⟨a, b, ha, hb, heq ?_⟩
  rw [ClosedGluingTheory.finrank_H_sum, ClosedGluingTheory.finrank_H_reverse, hS2]

end Manifold3.GenusBound
