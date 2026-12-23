/-
Loops read along different paths.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CutColour
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PathHom

/-!
# Changing the path

Loops read along two paths with the same ends differ by the loop of the two paths.

## Main definitions and results

* `LowDimensionalTopology.pathLoop`: the loop of two paths.
* `LowDimensionalTopology.pathHom_eq_conj`, `LowDimensionalTopology.map_pathHom`.
-/

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk
open Canon.CharacterVariety (pi1Image)

noncomputable section

namespace LowDimensionalTopology

variable {Z M N : Type} [TopologicalSpace Z] [TopologicalSpace M] [TopologicalSpace N] {x₀ x : M}

/-- The loop along a path and back along another. -/
def pathLoop (γ δ : Path x₀ x) : FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath (qmk (γ.trans δ.symm))

theorem pathHom_mk (f : C(Z, M)) {z : Z} (γ : Path x₀ (f z)) (l : Path z z) :
    pathHom f z γ (FundamentalGroup.fromPath (qmk l)) =
      FundamentalGroup.fromPath (qmk (γ.trans ((l.map f.continuous).trans γ.symm))) := by
  rw [pathHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq]
  show qmk (l.map f.continuous) = (qmk γ).symm.trans ((qmk _).trans (qmk γ))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem pathLoop_eq_one {γ δ : Path x₀ x} (h : γ.Homotopic δ) : pathLoop γ δ = 1 := by
  show qmk (γ.trans δ.symm) = qmk (Path.refl x₀)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.mk_refl]

/-- An element that carries a path to another is their loop. -/
theorem eq_pathLoop {γ δ : Path x₀ x} {g : FundamentalGroup M x₀}
    (h : g⁻¹.toPath.trans (qmk γ) = qmk δ) : g = pathLoop γ δ := by
  show g.toPath = qmk (γ.trans δ.symm)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, ← h]
  show g.toPath = (qmk γ).trans ((g.toPath.symm).trans (qmk γ)).symm
  induction g using Path.Homotopic.Quotient.ind with | mk g => ?_
  show qmk g = (qmk γ).trans (((qmk g).symm).trans (qmk γ)).symm
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- **Loops read along two paths differ by their loop.** -/
theorem pathHom_eq_conj (f : C(Z, M)) {z : Z} (γ δ : Path x₀ (f z))
    (p : FundamentalGroup Z z) :
    pathHom f z δ p = pathLoop γ δ * pathHom f z γ p * (pathLoop γ δ)⁻¹ := by
  induction p using Path.Homotopic.Quotient.ind with | mk l => ?_
  rw [show qmk l = FundamentalGroup.fromPath (qmk l) from rfl, pathHom_mk, pathHom_mk]
  show qmk _ = (qmk (γ.trans δ.symm)).symm.trans ((qmk _).trans (qmk (γ.trans δ.symm)))
  rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (qmk γ).symm (qmk γ),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (qmk γ).symm (qmk γ),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Homotopic paths read loops alike. -/
theorem pathHom_congr (f : C(Z, M)) {z : Z} {γ δ : Path x₀ (f z)} (h : γ.Homotopic δ) :
    pathHom f z δ = pathHom f z γ :=
  MonoidHom.ext fun p => by
    rw [pathHom_eq_conj f γ δ, pathLoop_eq_one h, one_mul, inv_one, mul_one]

/-- A map carries loops read along a path to those read along its image. -/
theorem map_pathHom (g : C(M, N)) (f : C(Z, M)) {z : Z} (γ : Path x₀ (f z))
    (p : FundamentalGroup Z z) :
    FundamentalGroup.map g x₀ (pathHom f z γ p) =
      pathHom (g.comp f) z (γ.map g.continuous) p := by
  induction p using Path.Homotopic.Quotient.ind with | mk l => ?_
  rw [show qmk l = FundamentalGroup.fromPath (qmk l) from rfl, pathHom_mk, pathHom_mk]
  show qmk ((γ.trans ((l.map f.continuous).trans γ.symm)).map g.continuous) = _
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

/-- Loops in a set, read along a path that ends in it, are in the group of the set. -/
theorem pathHom_mem {W : Set M} {y : M} (hy : y ∈ W) (f : C(Z, M)) (hf : ∀ p, f p ∈ W) {z : Z}
    (β : Path x₀ y) (a : Path y (f z)) (ha : ∀ t, a t ∈ W) (p : FundamentalGroup Z z) :
    pathHom f z (β.trans a) p ∈ pi1Image W ⟨y, hy⟩ β := by
  induction p using Path.Homotopic.Quotient.ind with | mk l => ?_
  refine (mem_pi1Image_iff hy β).2 ⟨a.trans ((l.symm.map f.continuous).trans a.symm), fun t => ?_,
    ?_⟩
  · simp only [Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp_apply]
    split_ifs <;> first | exact ha _ | exact hf _
  rw [show qmk l = FundamentalGroup.fromPath (qmk l) from rfl, pathHom_mk]
  show (qmk ((β.trans a).trans ((l.map f.continuous).trans (β.trans a).symm))).symm.trans
    (qmk β) = _
  rw [← Path.Homotopic.Quotient.mk_symm]
  simp only [Path.trans_symm, Path.symm_symm, Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- The loop of two paths only depends on their classes. -/
theorem pathLoop_congr {γ γ' δ δ' : Path x₀ x} (hγ : γ.Homotopic γ') (hδ : δ.Homotopic δ') :
    pathLoop γ δ = pathLoop γ' δ' := by
  show qmk (γ.trans δ.symm) = qmk (γ'.trans δ'.symm)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.eq.2 hγ, Path.Homotopic.Quotient.eq.2 hδ]

/-- Going on along one path does not change the loop of two paths. -/
theorem pathLoop_trans_right (γ δ : Path x₀ x) {y : M} (l : Path x y) :
    pathLoop (γ.trans l) (δ.trans l) = pathLoop γ δ := by
  show qmk ((γ.trans l).trans (δ.trans l).symm) = qmk (γ.trans δ.symm)
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (qmk l), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- A homeomorphism carries the group of a set to that of its image. -/
theorem map_pi1Image (H : M ≃ₜ N) (W : Set M) {y : M} (hy : y ∈ W) (β : Path x₀ y) :
    (pi1Image W ⟨y, hy⟩ β).map (FundamentalGroup.map (H : C(M, N)) x₀) =
      pi1Image (H '' W) ⟨H y, mem_image_of_mem H hy⟩ (β.map H.continuous) := by
  have key : ∀ (g : FundamentalGroup M x₀) (l : Path y y),
      g⁻¹.toPath.trans (qmk β) = (qmk β).trans (qmk l) →
      (FundamentalGroup.map (H : C(M, N)) x₀ g)⁻¹.toPath.trans (qmk (β.map H.continuous)) =
        (qmk (β.map H.continuous)).trans (qmk (l.map H.continuous)) := fun g l e => by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    have e' := congrArg (fun u => u.map (H : C(M, N))) e
    simp only [Canon.quotient_map_trans] at e'
    refine Eq.trans ?_ e'
    rw [← map_inv]
    rfl
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨l, hl, e⟩ := (mem_pi1Image_iff hy β).1 hg
    exact (mem_pi1Image_iff _ _).2
      ⟨l.map H.continuous, fun t => mem_image_of_mem H (hl t), key g l e⟩
  · obtain ⟨l', hl', e⟩ := (mem_pi1Image_iff _ _).1 hg
    let l : Path y y := (l'.map H.symm.continuous).cast (H.symm_apply_apply y).symm
      (H.symm_apply_apply y).symm
    have hmap : l.map H.continuous = l' := Path.ext (funext fun t => H.apply_symm_apply (l' t))
    let g₀ : FundamentalGroup M x₀ :=
      (FundamentalGroup.fromPath (qmk ((β.trans l).trans β.symm)))⁻¹
    have hg₀ : g₀⁻¹.toPath.trans (qmk β) = (qmk β).trans (qmk l) := by
      simp only [g₀, inv_inv]
      show (qmk ((β.trans l).trans β.symm)).trans (qmk β) = _
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    refine ⟨g₀, (mem_pi1Image_iff hy β).2 ⟨l, fun t => ?_, hg₀⟩, ?_⟩
    · obtain ⟨p, hp, hpt⟩ := hl' t
      show H.symm (l' t) ∈ W
      rwa [← hpt, H.symm_apply_apply]
    · have e' := key g₀ l hg₀
      rw [hmap, ← e] at e'
      refine inv_injective ?_
      have e'' := congrArg (fun u => u.trans (qmk (β.map H.continuous)).symm) e'
      simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] using e''

/-- The groups of a set along paths to two joined points of it are conjugate by their loop. -/
theorem pi1Image_eq_conj {W : Set M} {y y' : M} (hy : y ∈ W) (hy' : y' ∈ W) (β : Path x₀ y)
    (β' : Path x₀ y') (a : Path y y') (ha : ∀ t, a t ∈ W) :
    pi1Image W ⟨y, hy⟩ β =
      (pi1Image W ⟨y', hy'⟩ β').map (MulAut.conj (pathLoop β' (β.trans a))).toMonoidHom := by
  have hmove : pi1Image W ⟨y, hy⟩ β = pi1Image W ⟨y', hy'⟩ (β.trans a) := by
    ext g
    rw [mem_pi1Image_iff hy, mem_pi1Image_iff hy']
    constructor
    · rintro ⟨l, hl, e⟩
      refine ⟨a.symm.trans (l.trans a), fun t => ?_, ?_⟩
      · simp only [Path.trans_apply, Path.symm_apply]
        split_ifs <;> first | exact ha _ | exact hl _
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.trans_assoc, e]
      rw [Path.Homotopic.Quotient.trans_assoc (qmk β) (qmk a), Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
    · rintro ⟨l, hl, e⟩
      refine ⟨a.trans (l.trans a.symm), fun t => ?_, ?_⟩
      · simp only [Path.trans_apply, Path.symm_apply]
        split_ifs <;> first | exact ha _ | exact hl _
      have e' := congrArg (fun u => u.trans (qmk a).symm) e
      simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] using e'
  rw [hmove, pi1Image_eq_range, pi1Image_eq_range]
  ext g
  simp only [MonoidHom.mem_range, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨p, rfl⟩,
      (pathHom_eq_conj ⟨Subtype.val, continuous_subtype_val⟩ (z := (⟨y', hy'⟩ : W)) β'
        (β.trans a) p).symm⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, pathHom_eq_conj ⟨Subtype.val, continuous_subtype_val⟩ (z := (⟨y', hy'⟩ : W)) β'
      (β.trans a) p⟩

end LowDimensionalTopology

end
