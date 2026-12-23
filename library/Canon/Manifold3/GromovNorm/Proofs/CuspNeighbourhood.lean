import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Lemmas.Hyperbolic.CuspSlope
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Support

/-!
# Small neighbourhoods of the cusps

A complete hyperbolic 3-manifold of finite volume with orientation preserving group has open
neighbourhoods of its ends with compact complements, whose preimages are unions of horoballs any
two of which are equal or disjoint. As horoballs are straight convex, the singular simplices of
such a neighbourhood lift into straight convex sets over it, which is what straightening relative
to the ends needs; and every compact set misses all small enough neighbourhoods.

## Main definitions

* `Manifold3.Straighten.cuspRegion`: the image in the manifold of horoballs above a height.

## Main results

* `Manifold3.Straighten.exists_cuspNeighbourhoods`: the neighbourhoods of the ends.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Set SingularSubdivision
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Straighten

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}

/-- The horoball above height `T` in the coordinate `g`. -/
def highPart (g : SL(2, ℂ)) (T : ℝ) : Set UpperHalfSpace :=
  (fun p : UpperHalfSpace => g • p) '' {p | T < p.t}

/-- The image in the quotient of the horoballs above height `T` in finitely many coordinates. -/
def cuspRegion (g : Fin k → SL(2, ℂ)) (T : ℝ) : Set X :=
  ⋃ i, S.proj '' highPart (g i) T

/-- The horoballs above a height are straight convex. -/
theorem isStraightConvex_highPart (g : SL(2, ℂ)) (T : ℝ) : IsStraightConvex (highPart g T) :=
  (isStraightConvex_horoball T).image (moebius g)

/-- The horoballs above a height are open. -/
theorem isOpen_highPart (g : SL(2, ℂ)) (T : ℝ) : IsOpen (highPart g T) :=
  (moebius g).toHomeomorph.isOpenMap _
    (isOpen_lt continuous_const (continuous_snd.comp continuous_coords))

/-- Higher horoballs are smaller. -/
theorem highPart_anti (g : SL(2, ℂ)) {T T' : ℝ} (h : T ≤ T') : highPart g T' ⊆ highPart g T :=
  image_mono fun p (hp : T' < p.t) => h.trans_lt hp

/-- The region of the cusps is open. -/
theorem isOpen_cuspRegion (g : Fin k → SL(2, ℂ)) (T : ℝ) : IsOpen (cuspRegion S g T) :=
  isOpen_iUnion fun i => S.proj_isOpenMap _ (isOpen_highPart (g i) T)

/-- The cusps, with lattices of translations and disjointness of their horoballs, in the form of
`Hyperbolic.CompleteStructure.IsCuspBasis`. -/
structure CuspSystem (k : ℕ) where
  /-- The coordinates of the cusps. -/
  g : Fin k → SL(2, ℂ)
  /-- The first vectors. -/
  a : Fin k → ℂ
  /-- The second vectors. -/
  b : Fin k → ℂ
  /-- The first translations. -/
  m : Fin k → S.Γ
  /-- The second translations. -/
  l : Fin k → S.Γ
  linearIndependent : ∀ i, LinearIndependent ℝ ![a i, b i]
  apply_m : ∀ i p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
    g i • UpperHalfSpace.shift (a i) p
  apply_l : ∀ i p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
    g i • UpperHalfSpace.shift (b i) p
  eq_of_meet : ∀ i j, ∀ γ ∈ S.Γ, (γ '' horoball (g i) ∩ horoball (g j)).Nonempty →
    i = j ∧ γ ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  cover : ∃ K : Set UpperHalfSpace, IsCompact K ∧ ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i)

variable {S}

namespace CuspSystem

variable (C : CuspSystem S k)

/-- An element of the group taking a point of a horoball into one fixes the cusp and the heights
in it. -/
theorem eq_and_image_highPart {i j : Fin k} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ S.Γ) {T T' : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T')
    (h : (γ '' highPart (C.g i) T ∩ highPart (C.g j) T').Nonempty) :
    i = j ∧ ∀ R, γ '' highPart (C.g i) R = highPart (C.g i) R := by
  obtain ⟨hij, hcl⟩ := C.eq_of_meet i j γ hγ (h.mono (inter_subset_inter
    (image_mono (highPart_anti _ hT)) (highPart_anti _ hT')))
  exact ⟨hij, fun R =>
    image_smul_setOf_t_mem_of_mem_closure (C.apply_m i) (C.apply_l i) hcl (Ioi R)⟩

/-- Two translates of high horoballs are equal or disjoint. -/
theorem eq_or_disjoint {T : ℝ} (hT : 1 ≤ T) (u v : Fin k × S.Γ) :
    u.2.1 '' highPart (C.g u.1) T = v.2.1 '' highPart (C.g v.1) T ∨
      Disjoint (u.2.1 '' highPart (C.g u.1) T) (v.2.1 '' highPart (C.g v.1) T) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨q, ⟨p, hp, rfl⟩, r, hr, hrq⟩ := not_disjoint_iff.1 h
  have hγ : v.2.1⁻¹ * u.2.1 ∈ S.Γ := S.Γ.mul_mem (S.Γ.inv_mem v.2.2) u.2.2
  have hpr : (v.2.1⁻¹ * u.2.1) p = r := by
    rw [IsometryEquiv.mul_apply, ← hrq]
    exact v.2.1.symm_apply_apply r
  obtain ⟨hij, him⟩ := C.eq_and_image_highPart hγ hT hT ⟨r, ⟨p, hp, hpr⟩, hr⟩
  have hu : u.2.1 = v.2.1 * (v.2.1⁻¹ * u.2.1) := by group
  conv_lhs => rw [hu, IsometryEquiv.coe_mul, image_comp, him T, hij]

/-- The preimage of the region of the cusps is the union of the translates of the horoballs. -/
theorem preimage_cuspRegion (T : ℝ) :
    S.proj ⁻¹' cuspRegion S C.g T = ⋃ u : Fin k × S.Γ, u.2.1 '' highPart (C.g u.1) T := by
  ext p
  simp only [cuspRegion, mem_preimage, mem_iUnion]
  constructor
  · rintro ⟨i, q, hq, hqp⟩
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp
    exact ⟨(i, ⟨γ, hγ⟩), q, hq, rfl⟩
  · rintro ⟨u, q, hq, rfl⟩
    exact ⟨u.1, q, hq, (S.proj_apply_of_mem u.2.2 q).symm⟩

/-- The singular simplices of the region of the cusps lift into straight convex sets over it. -/
theorem exists_straightConvex_lift {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (σ : C(Splx n, X))
    (hσ : range σ ⊆ cuspRegion S C.g T) :
    ∃ K, IsStraightConvex K ∧ MapsTo S.proj K (cuspRegion S C.g T) ∧
      ∃ F : C(Splx n, UpperHalfSpace), range F ⊆ K ∧ (projMap S).comp F = σ := by
  have hpre : range (simplexLift S σ) ⊆ ⋃ u : Fin k × S.Γ, u.2.1 '' highPart (C.g u.1) T := by
    rw [← C.preimage_cuspRegion T]
    rintro _ ⟨t, rfl⟩
    refine hσ ⟨t, ?_⟩
    exact (ContinuousMap.congr_fun (projMap_comp_simplexLift S σ) t).symm
  obtain ⟨u, hu⟩ := (isPreconnected_range (simplexLift S σ).continuous
    ).exists_subset_of_subset_iUnion (range_nonempty _)
      (fun u => u.2.1.toHomeomorph.isOpenMap _ (isOpen_highPart (C.g u.1) T))
      (C.eq_or_disjoint hT) hpre
  refine ⟨_, (isStraightConvex_highPart (C.g u.1) T).image u.2.1, fun p hp => ?_, simplexLift S σ,
    hu, projMap_comp_simplexLift S σ⟩
  have hp' : p ∈ S.proj ⁻¹' cuspRegion S C.g T := by
    rw [C.preimage_cuspRegion T]
    exact mem_iUnion.2 ⟨u, hp⟩
  exact hp'

/-- The complement of the region of the cusps is compact. -/
theorem isCompact_compl_cuspRegion (T : ℝ) : IsCompact (cuspRegion S C.g T)ᶜ := by
  obtain ⟨K, hK, hcov⟩ := C.cover
  refine S.isCompact_compl_iUnion_proj_image (fun i => isOpen_highPart (C.g i) T)
    (K := K ∪ ⋃ i, moebius (C.g i) ''
      {p : UpperHalfSpace | ‖p.z‖ ≤ ‖C.a i‖ + ‖C.b i‖ ∧ p.t ∈ Icc 1 T})
    (hK.union (isCompact_iUnion fun i =>
      (isCompact_setOf_norm_z_le_and_t_mem_Icc _ one_pos T).image (moebius (C.g i)).continuous))
    fun p => ?_
  obtain ⟨γ, hγ, hp | hp⟩ := hcov p
  · exact ⟨γ, hγ, Or.inl (Or.inl hp)⟩
  obtain ⟨i, q, hq, hqp⟩ := mem_iUnion.1 hp
  rcases lt_or_ge T q.t with hTq | hqT
  · exact ⟨γ, hγ, Or.inr (mem_iUnion.2 ⟨i, q, hTq, hqp⟩)⟩
  obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (C.linearIndependent i) q.z
  refine ⟨((C.m i).1 ^ (-x) * (C.l i).1 ^ (-y)) * γ,
    S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.zpow_mem (C.m i).2 _) (S.Γ.zpow_mem (C.l i).2 _)) hγ,
    Or.inl (Or.inr (mem_iUnion.2 ⟨i, UpperHalfSpace.shift
      (((-x : ℤ) : ℂ) * C.a i + ((-y : ℤ) : ℂ) * C.b i) q, ⟨?_, hq.le, hqT⟩, ?_⟩))⟩
  · have e : (UpperHalfSpace.shift (((-x : ℤ) : ℂ) * C.a i + ((-y : ℤ) : ℂ) * C.b i) q).z =
        q.z - (x * C.a i + y * C.b i) := by
      show q.z + _ = _
      push_cast
      ring
    rw [e]
    exact hxy
  · rw [IsometryEquiv.mul_apply, ← hqp, zpow_mul_zpow_apply_smul (C.apply_m i) (C.apply_l i)]
    rfl

/-- The translates of a point have bounded heights in the cusps. -/
theorem exists_forall_t_le (p : UpperHalfSpace) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, ∀ γ ∈ S.Γ, ((C.g i)⁻¹ • γ p).t ≤ M := by
  by_cases h : ∃ i, ∃ γ ∈ S.Γ, 1 < ((C.g i)⁻¹ • γ p).t
  swap
  · push Not at h
    exact ⟨1, le_rfl, h⟩
  obtain ⟨i, γ, hγ, h1⟩ := h
  refine ⟨((C.g i)⁻¹ • γ p).t, h1.le, fun j δ hδ => ?_⟩
  rcases le_or_gt ((C.g j)⁻¹ • δ p).t 1 with h2 | h2
  · exact h2.trans h1.le
  have hi : ∀ {R}, R < ((C.g i)⁻¹ • γ p).t → γ p ∈ highPart (C.g i) R := fun hR =>
    ⟨_, hR, smul_inv_smul _ _⟩
  have hmap : (δ * γ⁻¹) (γ p) = δ p := by
    rw [IsometryEquiv.mul_apply]
    exact congrArg δ (γ.symm_apply_apply p)
  have hj : δ p ∈ highPart (C.g j) 1 := ⟨_, h2, smul_inv_smul _ _⟩
  obtain ⟨rfl, him⟩ := C.eq_and_image_highPart (S.Γ.mul_mem hδ (S.Γ.inv_mem hγ)) le_rfl le_rfl
    ⟨δ p, ⟨γ p, hi h1, hmap⟩, hj⟩
  by_contra! hlt
  have hmem : δ p ∈ highPart (C.g i) ((C.g i)⁻¹ • γ p).t := ⟨_, hlt, smul_inv_smul _ _⟩
  rw [← him] at hmem
  obtain ⟨r, ⟨q, hq, hqr⟩, hr⟩ := hmem
  have hrp : r = γ p := (δ * γ⁻¹).injective (hr.trans hmap.symm)
  rw [← hrp, ← hqr, inv_smul_smul] at hq
  exact lt_irrefl q.t hq

/-- A compact set of the manifold misses the region of the cusps above some height. -/
theorem exists_disjoint_cuspRegion {K : Set X} (hK : IsCompact K) :
    ∃ T : ℝ, Disjoint K (cuspRegion S C.g T) := by
  refine hK.induction_on (p := fun A => ∃ T : ℝ, Disjoint A (cuspRegion S C.g T))
    ⟨0, empty_disjoint _⟩ (fun A B hAB ⟨T, hT⟩ => ⟨T, hT.mono_left hAB⟩) ?_ fun x _ => ?_
  · rintro A B ⟨T, hT⟩ ⟨T', hT'⟩
    refine ⟨max T T', disjoint_union_left.2 ⟨hT.mono_right ?_, hT'.mono_right ?_⟩⟩
    · exact iUnion_mono fun i => image_mono (highPart_anti _ (le_max_left T T'))
    · exact iUnion_mono fun i => image_mono (highPart_anti _ (le_max_right T T'))
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨M, hM1, hM⟩ := C.exists_forall_t_le p
  refine ⟨S.proj '' Metric.ball p 1, mem_nhdsWithin_of_mem_nhds
    ((S.proj_isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨p, Metric.mem_ball_self one_pos, rfl⟩),
    M * Real.exp 1, disjoint_left.2 ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hmem
  obtain ⟨i, _, ⟨w, hw, rfl⟩, hwq⟩ := mem_iUnion.1 hmem
  obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hwq.symm
  have h1 : w.t ≤ ((C.g i)⁻¹ • γ p).t * Real.exp (dist w ((C.g i)⁻¹ • γ p)) :=
    t_le_mul_exp_dist _ _
  have h2 : dist w ((C.g i)⁻¹ • γ p) ≤ 1 := by
    rw [← dist_smul (C.g i), smul_inv_smul, show C.g i • w = γ q from hγq.symm, γ.dist_eq]
    exact (Metric.mem_ball.1 hq).le
  exact absurd (h1.trans (mul_le_mul (hM i γ hγ) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le
    (zero_le_one.trans hM1))) (not_le.2 hw)

end CuspSystem

/-- A complete hyperbolic manifold of finite volume with orientation preserving group has a
decreasing sequence of open neighbourhoods of its ends, with compact complements that absorb
every compact set, whose singular simplices lift into straight convex sets over them. -/
theorem exists_cuspNeighbourhoods (hΓ : S.Γ ≤ orientationPreserving) (hvol : S.volume < ⊤) :
    ∃ U : ℕ → Set X, Antitone U ∧ (∀ n, IsOpen (U n)) ∧ (∀ n, IsCompact (U n)ᶜ) ∧
      (∀ K : Set X, IsCompact K → ∃ n, Disjoint K (U n)) ∧
      ∀ n {d : ℕ} (σ : C(Splx d, X)), range σ ⊆ U n →
        ∃ K, IsStraightConvex K ∧ MapsTo S.proj K (U n) ∧
          ∃ F : C(Splx d, UpperHalfSpace), range F ⊆ K ∧ (projMap S).comp F = σ := by
  obtain ⟨k, ⟨⟨m, l, g, a, b, hab, hm, hl, hdisj, hcov⟩⟩⟩ := S.exists_cuspBasis_of_le hΓ hvol
  let C : CuspSystem S k := ⟨g, a, b, m, l, hab, hm, hl, hdisj, hcov⟩
  have h1 : ∀ n : ℕ, (1 : ℝ) ≤ n + 1 := fun n => le_add_of_nonneg_left n.cast_nonneg
  refine ⟨fun n => cuspRegion S C.g (n + 1), fun n n' h => iUnion_mono fun i => image_mono
    (highPart_anti _ (by simpa using h)), fun n => isOpen_cuspRegion S C.g _,
    fun n => C.isCompact_compl_cuspRegion _, fun K hK => ?_,
    fun n {d} σ hσ => C.exists_straightConvex_lift (h1 n) σ hσ⟩
  obtain ⟨T, hT⟩ := C.exists_disjoint_cuspRegion hK
  exact ⟨⌈T⌉₊, hT.mono_right (iUnion_mono fun i => image_mono
    (highPart_anti _ ((Nat.le_ceil T).trans (le_add_of_nonneg_right zero_le_one))))⟩

end Manifold3.Straighten
