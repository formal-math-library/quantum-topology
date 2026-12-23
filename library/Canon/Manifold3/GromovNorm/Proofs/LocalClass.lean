/-
The exact local class of the projection of a straight tetrahedron.
-/
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Canon.Lemmas.SingularHomology.ClassConstancy
import Canon.Manifold3.GromovNorm.Proofs.DegreeBound.Covering
import Canon.Manifold3.GromovNorm.Proofs.LocalClass.Simplex
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Descent
import Canon.TopManifold.ROrientation

/-!
# The exact local class of a straight tetrahedron of a hyperbolic manifold

Let `X ≃ H³/Γ` carry an orientation `μ`.  There is one sign `e` such that at every point
`y = proj p` off the images of the faces of a straight tetrahedron `v` the class of its
projection is `e` times the sum over `γ ∈ Γ` of the signs with which the tetrahedra `γ v` cover
`p`, times `μ y`.  In particular every element of `Γ` preserves the orientation.

Route: the classes are detected on the finite part of a fibre on the tetrahedron; a small positive
tetrahedron at each lift gives the sign, which is locally constant.

## Main results

* `Manifold3.Straighten.exists_sign_relativeClass_straightSimplex`: the local class.
* `Manifold3.Straighten.le_orientationPreserving_of_rOrientation`: the group of a hyperbolic
  structure on an oriented manifold consists of Möbius transformations.
-/

open Set Finsupp Topology Hyperbolic Hyperbolic.UpperHalfSpace SingularSubdivision
open AlgebraicTopology Module Filter Canon TopManifold
open Manifold3.GromovThurston
open Canon.UpperHalfSpace3 (lorentzPoint)

noncomputable section

universe u

namespace Manifold3.Straighten

variable {X : Type u} [TopologicalSpace X] (S : CompleteStructure X)

/-- A translate of a straight simplex has the same projection. -/
theorem projMap_comp_straightSimplex_translate
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hg : g ∈ S.Γ) {k : ℕ}
    (v : Fin (k + 1) → Hyperbolic.UpperHalfSpace) :
    (projMap S).comp (straightSimplex fun l => g (v l)) = (projMap S).comp (straightSimplex v) :=
  ContinuousMap.ext fun t => (congrArg S.proj (straightPoint_isometryEquiv g v t)).trans
    (S.proj_apply_of_mem hg _)

/-- A tetrahedron with faces off a fibre gives a relative cycle of the quotient. -/
theorem range_subset_of_proj_ne {v : Fin 4 → Hyperbolic.UpperHalfSpace} {y : X}
    (hv : ∀ i t, S.proj (straightSimplex v (face 2 i t)) ≠ y) :
    ∀ τ ∈ (sbdry X 2 (single ((projMap S).comp (straightSimplex v)) 1)).support,
      range τ ⊆ ({y}ᶜ : Set X) := by
  intro τ hτ
  obtain ⟨i, rfl⟩ := exists_face_of_mem_support_sbdry_single hτ
  rintro _ ⟨t, rfl⟩
  exact hv i t

/-- The translates that carry a point of a tetrahedron to `p` are finitely many. -/
theorem finite_setOf_inv_mem (p : Hyperbolic.UpperHalfSpace)
    {C : Set Hyperbolic.UpperHalfSpace} (hC : IsCompact C) :
    {γ : S.Γ | γ.1⁻¹ p ∈ C}.Finite := by
  refine Set.Finite.of_finite_image (f := fun γ : S.Γ => γ.1⁻¹ p)
    ((finite_fibre_inter S (S.proj p) hC).subset ?_) fun γ _ γ' _ h => ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨hγ, S.proj_apply_of_mem (S.Γ.inv_mem γ.2) p⟩
  · have h' : (γ'.1 * γ.1⁻¹) p = p :=
      (congrArg γ'.1 h).trans (IsometryEquiv.apply_inv_self _ _)
    exact Subtype.ext (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem γ'.2 (S.Γ.inv_mem γ.2)) p h')).symm

/-- **The class on the quotient** of a straight tetrahedron is the sum of its signs at the lifts
times the class of one small positive tetrahedron. -/
theorem relativeClass_eq_finsum_smul (p : Hyperbolic.UpperHalfSpace)
    {u v : Fin 4 → Hyperbolic.UpperHalfSpace} (hu : orientSign u p = 1)
    (huniq : ∀ t, S.proj (straightSimplex u t) = S.proj p → straightSimplex u t = p)
    (hv : ∀ i t, S.proj (straightSimplex v (face 2 i t)) ≠ S.proj p) :
    relativeClass ({S.proj p}ᶜ : Set X) (single ((projMap S).comp (straightSimplex v)) 1) =
      (∑ᶠ γ : S.Γ, orientSign (fun l => γ.1 (v l)) p) •
        relativeClass ({S.proj p}ᶜ : Set X)
          (single ((projMap S).comp (straightSimplex u)) 1) := by
  classical
  set G := (finite_setOf_inv_mem S p (isCompact_range_straightSimplex v)).toFinset
  have hG : ∀ γ : S.Γ, γ ∈ G ↔ γ.1⁻¹ p ∈ range (straightSimplex v) := fun γ =>
    Set.Finite.mem_toFinset _
  set a : S.Γ → ℤ := fun γ => orientSign (fun l => γ.1 (v l)) p
  rw [finsum_eq_sum_of_support_subset _ (s := G) fun γ hγ => by
    refine (hG γ).2 ?_
    obtain ⟨t, ht⟩ := mem_range_of_orientSign_ne_zero hγ
    rw [straightSimplex_apply, straightPoint_isometryEquiv] at ht
    exact ⟨t, by rw [← ht, straightSimplex_apply]; exact (γ.1.symm_apply_apply _).symm⟩]
  -- the small tetrahedron at a lift
  set u' : S.Γ → Fin 4 → Hyperbolic.UpperHalfSpace := fun γ l => γ.1⁻¹ (u l)
  have hu'pt : ∀ γ : S.Γ, ∀ t, straightSimplex (u' γ) t = γ.1⁻¹ (straightSimplex u t) :=
    fun γ t => straightPoint_isometryEquiv γ.1⁻¹ u t
  have hu'uniq : ∀ γ : S.Γ, ∀ t, S.proj (straightSimplex (u' γ) t) = S.proj p →
      straightSimplex (u' γ) t = γ.1⁻¹ p := fun γ t h => by
    rw [hu'pt] at h ⊢
    rw [S.proj_apply_of_mem (S.Γ.inv_mem γ.2)] at h
    rw [huniq t h]
  have huav : AvoidsFaces u p := avoidsFaces_of_orientSign_ne_zero (by rw [hu]; exact one_ne_zero)
  have hufaces : ∀ i t, S.proj (straightSimplex u (face 2 i t)) ≠ S.proj p := fun i t h =>
    huav i t (huniq _ h)
  have hu'faces : ∀ (γ : S.Γ) i t, S.proj (straightSimplex (u' γ) (face 2 i t)) ≠ S.proj p := by
    intro γ i t h
    rw [hu'pt, S.proj_apply_of_mem (S.Γ.inv_mem γ.2)] at h
    exact hufaces i t h
  have hu'sign : ∀ γ : S.Γ, orientSign (u' γ) (γ.1⁻¹ p) ≠ 0 ∧ ∀ w,
      orientSign (fun l => γ.1 (w l)) p =
        orientSign (u' γ) (γ.1⁻¹ p) * orientSign w (γ.1⁻¹ p) := by
    intro γ
    obtain ⟨d, hd, -, hsign⟩ := exists_orientSign_isometry γ.1
    have h1 := hsign (u' γ) (γ.1⁻¹ p)
    simp only [u', IsometryEquiv.apply_inv_self, hu] at h1
    have hne : orientSign (u' γ) (γ.1⁻¹ p) ≠ 0 := fun h => by
      rw [show (fun l => γ.1⁻¹ (u l)) = u' γ from rfl, h, mul_zero] at h1
      exact one_ne_zero h1
    refine ⟨hne, fun w => ?_⟩
    have h2 := hsign w (γ.1⁻¹ p)
    rw [IsometryEquiv.apply_inv_self] at h2
    rw [h2]
    congr 1
    calc (SignType.sign d : ℤ)
        = (SignType.sign d : ℤ) * (orientSign (u' γ) (γ.1⁻¹ p) * orientSign (u' γ) (γ.1⁻¹ p)) := by
          rw [orientSign_mul_self hne, mul_one]
      _ = _ := by rw [← mul_assoc, ← h1, one_mul]
  -- the piece of hyperbolic space in which the fibre is on the tetrahedron
  set W : Set Hyperbolic.UpperHalfSpace :=
    (S.proj ⁻¹' {S.proj p} \ range (straightSimplex v))ᶜ
  have hW : IsOpen W := (isClosed_fibre_diff S _ _).isOpen_compl
  have hvW : ∀ t, straightSimplex v t ∈ W := fun t h => h.2 (mem_range_self t)
  have hu'W : ∀ γ ∈ G, ∀ t, straightSimplex (u' γ) t ∈ W := fun γ hγ t h =>
    h.2 (hu'uniq γ t h.1 ▸ (hG γ).1 hγ)
  let sv : C(Splx 3, ↥W) := ⟨fun t => ⟨_, hvW t⟩, (straightSimplex v).continuous.subtype_mk _⟩
  let su : ↥G → C(Splx 3, ↥W) := fun γ =>
    ⟨fun t => ⟨_, hu'W γ γ.2 t⟩, (straightSimplex (u' γ)).continuous.subtype_mk _⟩
  let ι : C(↥W, Hyperbolic.UpperHalfSpace) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hW.isOpenEmbedding_subtypeVal
  let g : C(↥W, X) := (projMap S).comp ι
  have hfin : {w : ↥W | g w = S.proj p}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val)
      ((finite_fibre_inter S (S.proj p) (isCompact_range_straightSimplex v)).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨not_not.1 fun h => w.2 ⟨hw, h⟩, hw⟩
  set F := hfin.toFinset
  have hF : ∀ w, w ∈ F ↔ g w = S.proj p := fun w => hfin.mem_toFinset
  -- the cycles
  have hvc : ∀ τ ∈ (sbdry ↥W 2 (single sv 1)).support, range τ ⊆ ((↑F : Set ↥W))ᶜ := by
    intro τ hτ
    obtain ⟨i, rfl⟩ := exists_face_of_mem_support_sbdry_single hτ
    rintro _ ⟨t, rfl⟩ h
    exact hv i t ((hF _).1 h)
  have huc : ∀ γ ∈ (Finset.univ : Finset ↥G), ∀ τ ∈ (sbdry ↥W 2 (single (su γ) 1)).support,
      range τ ⊆ ((↑F : Set ↥W))ᶜ := by
    intro γ _ τ hτ
    obtain ⟨i, rfl⟩ := exists_face_of_mem_support_sbdry_single hτ
    rintro _ ⟨t, rfl⟩ h
    exact hu'faces γ.1 i t ((hF _).1 h)
  set z := single sv (1 : ℤ) - ∑ γ : ↥G, a γ • single (su γ) 1 with hz
  have hzc : ∀ τ ∈ (sbdry ↥W 2 z).support, range τ ⊆ ((↑F : Set ↥W))ᶜ := by
    intro τ hτ
    rw [hz, map_sub] at hτ
    rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
    · exact hvc τ h
    · exact range_subset_of_mem_support_sbdry_sum _ _ _ huc τ h
  -- it vanishes at every point of the fibre
  have hzero : relativeClass ((↑F : Set ↥W))ᶜ z = 0 := by
    refine isDetectedAlong_finset ℤ (d := 2) (by simp) (kleinMap.comp ι)
      (isOpenEmbedding_kleinMap.comp hι) F _ fun w hw => ?_
    have hwF : ({w} : Set ↥W) ⊆ ↑F := singleton_subset_iff.2 hw
    refine (map_id_relativeClass (compl_subset_compl.2 hwF) z hzc).trans ?_
    have hzw : ∀ τ ∈ (sbdry ↥W 2 z).support, range τ ⊆ ({w}ᶜ : Set ↥W) := fun τ hτ =>
      (hzc τ hτ).trans (compl_subset_compl.2 hwF)
    have hm : MapsTo ι ({w}ᶜ : Set ↥W) ({ι w}ᶜ : Set Hyperbolic.UpperHalfSpace) :=
      fun _ hx h => hx (hι.injective h)
    refine (homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ ι hι w isClosed_singleton
      hm 3).1 ((map_relativeClass ι hm z hzw).trans (Eq.trans ?_ (map_zero _).symm))
    -- the classes in hyperbolic space
    set q : Hyperbolic.UpperHalfSpace := ι w
    have hqp : S.proj q = S.proj p := (hF w).1 hw
    have hqv : AvoidsFaces v q := fun i t h => hv i t ((congrArg S.proj h).trans hqp)
    have hqu : ∀ γ ∈ (Finset.univ : Finset ↥G), AvoidsFaces (u' γ) q := fun γ _ i t h =>
      hu'faces γ.1 i t ((congrArg S.proj h).trans hqp)
    obtain ⟨γ₀, hγ₀⟩ := S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hqp
    have hq : γ₀.1⁻¹⁻¹ p = q := by rw [inv_inv]; exact hγ₀
    set δ : S.Γ := γ₀⁻¹ with hδ
    have hδq : δ.1⁻¹ p = q := hq
    have hδG : δ ∈ G := (hG δ).2 (by
      rw [hδq]
      exact not_not.1 fun h => w.2 ⟨hqp, h⟩)
    obtain ⟨κ, hκ⟩ := exists_localClass_eq q
    have hpush : push ι 3 z =
        single (straightSimplex v) (1 : ℤ) - ∑ γ : ↥G, a γ • single (straightSimplex (u' γ)) 1 := by
      simp only [hz, map_sub, map_sum, map_zsmul, push_single]
      rfl
    have hcu : ∀ γ ∈ (Finset.univ : Finset ↥G), ∀ τ ∈ (sbdry Hyperbolic.UpperHalfSpace 2
        (single (straightSimplex (u' γ)) 1)).support,
        range τ ⊆ ({q}ᶜ : Set Hyperbolic.UpperHalfSpace) :=
      fun γ hγ => range_subset_of_avoidsFaces (hqu γ hγ)
    rw [hpush, relativeClass_sub _ _ (range_subset_of_avoidsFaces hqv)
      (range_subset_of_mem_support_sbdry_sum _ _ _ hcu), relativeClass_finsetSum _ _ _ hcu,
      Finset.sum_eq_single (⟨δ, hδG⟩ : ↥G)]
    · change localClass q v - a δ • localClass q (u' δ) = 0
      rw [hκ v hqv, hκ (u' δ) (hqu ⟨δ, hδG⟩ (Finset.mem_univ _)), smul_smul, sub_eq_zero]
      congr 1
      have h := (hu'sign δ).2 v
      have h1 := orientSign_mul_self (hu'sign δ).1
      rw [hδq] at h h1
      change orientSign v q = orientSign (fun l => δ.1 (v l)) p * _
      rw [h, mul_comm (orientSign (u' δ) q) (orientSign v q), mul_assoc, h1, mul_one]
    · intro γ _ hγ
      refine (congrArg (a γ • ·) (localClass_eq_zero_of_notMem ?_)).trans (zsmul_zero _)
      rintro ⟨t, ht⟩
      have h := hu'uniq γ.1 t (by rw [ht, hqp])
      rw [ht, ← hδq] at h
      have h' : (γ.1.1 * δ.1⁻¹) p = p :=
        (congrArg γ.1.1 h).trans (IsometryEquiv.apply_inv_self _ _)
      exact hγ (Subtype.ext (Subtype.ext
        (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem γ.1.2 (S.Γ.inv_mem δ.2)) p h'))))
    · exact fun h => absurd (Finset.mem_univ _) h
  -- on the quotient
  obtain ⟨b, e, hbe, he⟩ := (relativeClass_eq_zero_iff z hzc).1 hzero
  have hXv := range_subset_of_proj_ne S hv
  have hXu : ∀ γ ∈ (Finset.univ : Finset ↥G), ∀ τ ∈ (sbdry X 2
      (single ((projMap S).comp (straightSimplex u)) 1)).support,
      range τ ⊆ ({S.proj p}ᶜ : Set X) := fun _ _ => range_subset_of_proj_ne S hufaces
  have hpush : push g 3 z = single ((projMap S).comp (straightSimplex v)) (1 : ℤ) -
      ∑ γ : ↥G, a γ • single ((projMap S).comp (straightSimplex u)) 1 := by
    simp only [hz, map_sub, map_sum, map_zsmul, push_single]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← projMap_comp_straightSimplex_translate S (S.Γ.inv_mem γ.1.2) u]
    rfl
  have hX : relativeClass ({S.proj p}ᶜ : Set X) (push g 3 z) = 0 := by
    refine (relativeClass_eq_zero_iff _ fun τ hτ => ?_).2 ⟨push g 4 b, push g 3 e, ?_,
      fun τ hτ => ?_⟩
    · rw [← push_sbdry] at hτ
      obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
      rintro _ ⟨t, rfl⟩ h
      exact hzc τ' hτ' (mem_range_self t) ((hF _).2 h)
    · rw [hbe, map_add, push_sbdry]
    · obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
      rintro _ ⟨t, rfl⟩ h
      exact he τ' hτ' (mem_range_self t) ((hF _).2 h)
  rw [hpush, relativeClass_sub _ _ hXv (range_subset_of_mem_support_sbdry_sum _ _ _ hXu),
    relativeClass_finsetSum _ _ _ hXu, sub_eq_zero] at hX
  rw [hX]
  exact (map_sum (zmultiplesHom _ (relativeClass ({S.proj p}ᶜ : Set X)
      (single ((projMap S).comp (straightSimplex u)) 1))) (fun γ : ↥G => a γ)
        Finset.univ).symm.trans
    (congrArg (fun k : ℤ => k • relativeClass ({S.proj p}ᶜ : Set X)
      (single ((projMap S).comp (straightSimplex u)) 1)) (Finset.sum_coe_sort G a))

/-- Every point has a small positive tetrahedron, injectively projected, whose class freely
generates the local homology. -/
theorem exists_small_generator (p : Hyperbolic.UpperHalfSpace) :
    ∃ u : Fin 4 → Hyperbolic.UpperHalfSpace, orientSign u p = 1 ∧
      (∀ t t', S.proj (straightSimplex u t) = S.proj (straightSimplex u t') →
        straightSimplex u t = straightSimplex u t') ∧
      Function.Bijective fun k : ℤ => k • relativeClass ({S.proj p}ᶜ : Set X)
        (single ((projMap S).comp (straightSimplex u)) 1) := by
  have := S.t2Space_and_secondCountableTopology.1
  obtain ⟨e, hpe, he⟩ := isLocalHomeomorph_proj S p
  obtain ⟨u, hue, hu⟩ := exists_orientSign_eq_one p (e.open_source.mem_nhds hpe)
  have hinjp : ∀ t t', S.proj (straightSimplex u t) = S.proj (straightSimplex u t') →
      straightSimplex u t = straightSimplex u t' := fun t t' h =>
    e.injOn (hue (mem_range_self t)) (hue (mem_range_self t')) (by rwa [← he])
  have hne : orientSign u p ≠ 0 := by rw [hu]; exact one_ne_zero
  have hli : LinearIndependent ℝ fun i => toHyperboloid (u i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (orientSign_ne_zero_iff.1 hne).1
  let U : Set (ULift.{u} Hyperbolic.UpperHalfSpace) := ULift.down ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage continuous_uliftDown
  let eH : ULift.{u} Hyperbolic.UpperHalfSpace ≃ₜ Hyperbolic.UpperHalfSpace := Homeomorph.ulift
  let eE : ULift.{u} (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := Homeomorph.ulift
  let j : C(↥U, ULift.{u} (Fin 3 → ℝ)) :=
    ⟨fun x => eE.symm (kleinMap (eH x.1)), by fun_prop⟩
  have hj : IsOpenEmbedding j :=
    eE.symm.isOpenEmbedding.comp (isOpenEmbedding_kleinMap.comp
      (eH.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal))
  let g : C(↥U, X) := ⟨fun x => S.proj (eH x.1),
    (isLocalHomeomorph_proj S).continuous.comp (eH.continuous.comp continuous_subtype_val)⟩
  have hg : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap g.continuous (fun x y h => ?_)
      ((isLocalHomeomorph_proj S).isOpenMap.comp (eH.isOpenMap.comp hU.isOpenMap_subtype_val))
    have h' : e (eH x.1) = e (eH y.1) := by rw [← he]; exact h
    exact Subtype.ext (eH.injective (e.injOn x.2 y.2 h'))
  let τ : C(stdSimplex ℝ (Fin 4), ↥U) :=
    ⟨fun t => ⟨eH.symm (straightSimplex u t), hue (mem_range_self t)⟩,
      (eH.symm.continuous.comp (straightSimplex u).continuous).subtype_mk _⟩
  have hτ : ∀ A : Set (stdSimplex ℝ (Fin 4)),
      τ '' A = (fun x : ↥U => eH x.1) ⁻¹' (straightSimplex u '' A) := by
    intro A
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (eH.apply_symm_apply _).symm⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, Subtype.ext (eH.injective ((eH.apply_symm_apply _).trans h))⟩
  have hinj : Function.Injective τ := fun t t' h =>
    straightSimplex_injective hli (eH.symm.injective (congrArg Subtype.val h))
  have hopen : IsOpen (τ '' {t | ∀ i, t i ≠ 0}) := by
    rw [hτ]
    exact (isOpen_straightSimplex_interior hli).preimage
      (eH.continuous.comp continuous_subtype_val)
  have hconv : Convex ℝ (j '' (τ '' {t | ∀ i, t i ≠ 0})) := by
    have himage : j '' (τ '' {t | ∀ i, t i ≠ 0}) = eE ⁻¹'
        (kleinMap '' (straightSimplex u '' {t | ∀ i, t i ≠ 0})) := by
      rw [← image_comp, ← image_comp, ← eE.image_symm, ← image_comp]
      refine image_congr fun t _ => ?_
      change eE.symm (kleinMap (eH (eH.symm (straightSimplex u t)))) = _
      rw [eH.apply_symm_apply]
      rfl
    rw [himage]
    exact (convex_kleinMap_straightSimplex_interior hli).linear_preimage
      (ULift.moduleEquiv (R := ℝ) (M := Fin 3 → ℝ)).toLinearMap
  have huav := avoidsFaces_of_orientSign_ne_zero hne
  obtain ⟨w₀, hw₀⟩ := mem_range_of_orientSign_ne_zero hne
  let w : ↥U := ⟨eH.symm p, hpe⟩
  have hwmem : w ∈ τ '' {t | ∀ i, t i ≠ 0} := by
    refine ⟨w₀, fun i hi => ?_, Subtype.ext (congrArg eH.symm hw₀)⟩
    obtain ⟨t, ht⟩ : w₀ ∈ range (stdFace (n := 2) i) := by rw [range_stdFace]; exact hi
    exact huav i t ((congrArg (straightSimplex u) ht).trans hw₀)
  have hface : ∀ (i : Fin 4) (x : stdSimplex ℝ (Fin 3)), τ (stdFace i x) ≠ w := fun i x h =>
    huav i x (eH.symm.injective (congrArg Subtype.val h))
  have hwp : g w = S.proj p := congrArg S.proj (eH.apply_symm_apply p)
  have hgen := (bijective_zsmul_ofSimplex_comp_iff g hg hwp τ hface).2
    (bijective_smul_ofSimplex_interior j hj τ hinj hopen hconv hwmem)
  have hgτ : g.comp τ = (projMap S).comp (straightSimplex u) :=
    ContinuousMap.ext fun t => congrArg S.proj (eH.apply_symm_apply _)
  rw [hgτ, ← relativeClass_single] at hgen
  exact ⟨u, hu, hinjp, hgen⟩

/-- The class of a straight tetrahedron is an integer times each free generator, at most the
number of the points of the tetrahedron over the point in absolute value. -/
theorem exists_relativeClass_straightSimplex_eq_zsmul (v : Fin 4 → Hyperbolic.UpperHalfSpace)
    (q : Hyperbolic.UpperHalfSpace)
    (hv : ∀ i t, S.proj (straightSimplex v (face 2 i t)) ≠ S.proj q)
    (κ : relativeHomology ℤ (univ : Set X) ({S.proj q}ᶜ : Set X) (subset_univ _) 3)
    (hκ : Function.Bijective fun r : ℤ => r • κ) :
    ∃ m : ℤ, m.natAbs ≤ (range (straightSimplex v) ∩ S.proj ⁻¹' {S.proj q}).ncard ∧
      relativeClass ({S.proj q}ᶜ : Set X) (single ((projMap S).comp (straightSimplex v)) 1) =
        m • κ := by
  classical
  obtain ⟨u, hu, hinj, hgen⟩ := exists_small_generator S q
  obtain ⟨w, hw⟩ := mem_range_of_orientSign_ne_zero (v := u) (q := q)
    (by rw [hu]; exact one_ne_zero)
  obtain ⟨ε, hε, hεκ⟩ := exists_natAbs_eq_one_smul_eq hgen hκ
  refine ⟨(∑ᶠ γ : S.Γ, orientSign (fun l => γ.1 (v l)) q) * ε, ?_, ?_⟩
  · set G := (finite_setOf_inv_mem S q (isCompact_range_straightSimplex v)).toFinset
    rw [Int.natAbs_mul, hε, mul_one, finsum_eq_sum_of_support_subset _ (s := G) fun γ hγ => by
      obtain ⟨t, ht⟩ := mem_range_of_orientSign_ne_zero hγ
      rw [straightSimplex_apply, straightPoint_isometryEquiv] at ht
      exact (Set.Finite.mem_toFinset _).2
        ⟨t, by rw [← ht, straightSimplex_apply]; exact (γ.1.symm_apply_apply _).symm⟩]
    refine ((Int.natAbs_sum_le _ _).trans (Finset.sum_le_card_nsmul G _ 1 fun γ _ => ?_)).trans ?_
    · by_cases h : orientSign (fun l => γ.1 (v l)) q = 0
      · simp [h]
      · exact (Int.isUnit_iff_natAbs_eq.1 (.of_mul_eq_one _ (orientSign_mul_self h))).le
    · rw [smul_eq_mul, mul_one, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun γ : S.Γ => γ.1⁻¹ q) (fun γ hγ => ?_)
        (fun γ _ γ' _ h => ?_) (finite_fibre_inter S _ (isCompact_range_straightSimplex v))
      · exact ⟨(Set.Finite.mem_toFinset
            (finite_setOf_inv_mem S q (isCompact_range_straightSimplex v))).1 hγ,
          S.proj_apply_of_mem (S.Γ.inv_mem γ.2) q⟩
      · have h' : (γ'.1 * γ.1⁻¹) q = q :=
          (congrArg γ'.1 h).trans (IsometryEquiv.apply_inv_self _ _)
        exact Subtype.ext
          (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem γ'.2 (S.Γ.inv_mem γ.2)) q h')).symm
  · rw [relativeClass_eq_finsum_smul S q hu
      (fun t h => (hinj t w (by rw [h, hw])).trans hw) hv, hεκ, smul_smul]

variable (μ : ROrientation ℤ 3 X)

/-- Every point has a small positive tetrahedron, injectively projected, whose class is a unit
times the orientation, which is the only multiple it is. -/
theorem exists_small_simplex (p : Hyperbolic.UpperHalfSpace) :
    ∃ u : Fin 4 → Hyperbolic.UpperHalfSpace, orientSign u p = 1 ∧
      (∀ t t', S.proj (straightSimplex u t) = S.proj (straightSimplex u t') →
        straightSimplex u t = straightSimplex u t') ∧
      (Function.Injective fun k : ℤ => k • (μ.toFun (S.proj p)).val) ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        relativeClass ({S.proj p}ᶜ : Set X) (single ((projMap S).comp (straightSimplex u)) 1) =
          ε • (μ.toFun (S.proj p)).val := by
  obtain ⟨u, hu, hinjp, hgen⟩ := exists_small_generator S p
  set κ := relativeClass ({S.proj p}ᶜ : Set X)
    (single ((projMap S).comp (straightSimplex u)) 1)
  set m := (μ.toFun (S.proj p)).val
  obtain ⟨k, hk⟩ := hgen.2 m
  obtain ⟨l, hl'⟩ := Submodule.mem_span_singleton.1
    ((μ.toFun (S.proj p)).span_eq_top.symm ▸ (Submodule.mem_top : κ ∈ (⊤ : Submodule ℤ _)))
  have hl : l • m = κ := (int_smul_eq_zsmul _ l m).symm.trans hl'
  have hkm : k • κ = m := hk
  have hlk : l * k = 1 := by
    refine hgen.1 ?_
    change (l * k) • κ = (1 : ℤ) • κ
    rw [one_smul, mul_smul, hkm, hl]
  refine ⟨u, hu, hinjp, fun a b hab => ?_, l, Int.eq_one_or_neg_one_of_mul_eq_one hlk, hl.symm⟩
  have h' : (a * k) • κ = (b * k) • κ := by
    rw [mul_smul, mul_smul, hkm]
    exact hab
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hlk) (hgen.1 h')

/-- **One sign for all tetrahedra.** -/
theorem exists_sign_relativeClass_straightSimplex_orientSign :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ (v : Fin 4 → Hyperbolic.UpperHalfSpace) (p : Hyperbolic.UpperHalfSpace),
        (∀ i t, S.proj (straightSimplex v (face 2 i t)) ≠ S.proj p) →
        relativeClass ({S.proj p}ᶜ : Set X) (single ((projMap S).comp (straightSimplex v)) 1) =
          (e * ∑ᶠ γ : S.Γ, orientSign (fun l => γ.1 (v l)) p) • (μ.toFun (S.proj p)).val := by
  classical
  have := S.t2Space_and_secondCountableTopology.1
  choose u hu hinj hμinj ε hε hclass using fun p => exists_small_simplex S μ p
  have huniq : ∀ p t, S.proj (straightSimplex (u p) t) = S.proj p →
      straightSimplex (u p) t = p := by
    intro p t h
    obtain ⟨t₀, ht₀⟩ := mem_range_of_orientSign_ne_zero (v := u p) (q := p)
      (by rw [hu]; exact one_ne_zero)
    exact (hinj p t t₀ (h.trans (congrArg S.proj ht₀).symm)).trans ht₀
  have key : ∀ v p, (∀ i t, S.proj (straightSimplex v (face 2 i t)) ≠ S.proj p) →
      relativeClass ({S.proj p}ᶜ : Set X) (single ((projMap S).comp (straightSimplex v)) 1) =
        (ε p * ∑ᶠ γ : S.Γ, orientSign (fun l => γ.1 (v l)) p) • (μ.toFun (S.proj p)).val :=
    fun v p hv => by
      rw [relativeClass_eq_finsum_smul S p (hu p) (huniq p) hv, hclass, smul_smul, mul_comm]
  -- the sign is locally constant
  have hconst : IsLocallyConstant ε := by
    refine (IsLocallyConstant.iff_eventually_eq ε).2 fun p₀ => ?_
    have hne : orientSign (u p₀) p₀ ≠ 0 := by rw [hu]; exact one_ne_zero
    have hdet := (orientSign_ne_zero_iff.1 hne).1
    have hli : LinearIndependent ℝ fun i => toHyperboloid (u p₀ i) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hdet
    set O := straightSimplex (u p₀) '' {t | ∀ i, t i ≠ 0}
    have hpre : IsPreconnected {t : Splx 3 | ∀ i, t i ≠ 0} := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 (Convex.isPreconnected ?_)
      have : Subtype.val '' {t : Splx 3 | ∀ i, t i ≠ 0} =
          stdSimplex ℝ (Fin 4) ∩ univ.pi fun _ => Ioi 0 := by
        ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t.2, fun i _ => (stdSimplex.zero_le t i).lt_of_ne' (ht i)⟩
        · rintro ⟨hx, hpos⟩
          exact ⟨⟨x, hx⟩, fun i => (hpos i (mem_univ i)).ne', rfl⟩
      rw [this]
      exact (convex_stdSimplex ℝ _).inter (convex_pi fun _ _ => convex_Ioi 0)
    have hOopen : IsOpen O := isOpen_straightSimplex_interior hli
    have hp₀O : p₀ ∈ O := by
      obtain ⟨t, ht⟩ := mem_range_of_orientSign_ne_zero hne
      refine ⟨t, fun i hi => ?_, ht⟩
      obtain ⟨s, hs⟩ : t ∈ range (stdFace (n := 2) i) := by rw [range_stdFace]; exact hi
      exact avoidsFaces_of_orientSign_ne_zero hne i s
        ((congrArg (straightSimplex (u p₀)) hs).trans ht)
    have hOs : ∀ q ∈ O, orientSign (u p₀) q = 1 := by
      rintro _ ⟨t, ht, rfl⟩
      have hne' : orientSign (u p₀) (straightSimplex (u p₀) t) ≠ 0 := by
        obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ toHyperboloid (straightSimplex (u p₀) t) =
            r • weightedSum (u p₀) t :=
          ⟨_, inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 (weightedSum_mem_futureCone (u p₀) t).1)),
            toHyperboloid_rayPoint (weightedSum_mem_futureCone (u p₀) t)⟩
        refine orientSign_ne_zero_iff.2 ⟨hdet, fun i => r * t i,
          fun i => mul_pos hr ((stdSimplex.zero_le t i).lt_of_ne' (ht i)), ?_⟩
        rw [hr']
        simp [weightedSum, Finset.smul_sum, smul_smul]
      rw [orientSign_eq_sign hne', ← orientSign_eq_sign hne, hu]
    filter_upwards [hOopen.mem_nhds hp₀O] with q hq
    have hsum : ∀ r ∈ O, ∑ᶠ γ : S.Γ, orientSign (fun l => γ.1 (u p₀ l)) r = 1 := by
      intro r hr
      rw [finsum_eq_single _ 1 fun γ hγ => ?_]
      · exact hOs r hr
      · refine orientSign_eq_zero_of_notMem fun ⟨t, ht⟩ => hγ (Subtype.ext (S.free _ γ.2 r ?_))
        rw [straightSimplex_apply, straightPoint_isometryEquiv] at ht
        obtain ⟨t', -, ht'⟩ := hr
        have h := hinj p₀ t t' (by
          rw [ht', ← ht, straightSimplex_apply, S.proj_apply_of_mem γ.2])
        rw [straightSimplex_apply, ht'] at h
        rw [h] at ht
        exact ht
    have hfaces : ∀ r ∈ O, ∀ i t,
        S.proj (straightSimplex (u p₀) (face 2 i t)) ≠ S.proj r := by
      rintro _ ⟨t', ht', rfl⟩ i t h
      exact avoidsFaces_of_orientSign_ne_zero (by rw [hOs _ ⟨t', ht', rfl⟩]; exact one_ne_zero)
        i t (hinj p₀ _ _ h)
    -- constancy of the class
    have hchart : ∀ y ∈ projMap S '' O,
        ∃ E : OpenPartialHomeomorph X (ULift.{u} (Fin 3 → ℝ)), y ∈ E.source := by
      rintro _ ⟨r, -, rfl⟩
      obtain ⟨e, hre, he⟩ := isLocalHomeomorph_proj S r
      have : Nonempty Hyperbolic.UpperHalfSpace := ⟨p₀⟩
      refine ⟨e.symm.trans ((isOpenEmbedding_kleinMap.toOpenPartialHomeomorph kleinMap).trans
        Homeomorph.ulift.symm.toOpenPartialHomeomorph), ?_⟩
      refine ⟨?_, ?_⟩
      · change S.proj r ∈ e.target
        rw [he]
        exact e.map_source hre
      · simp
    have hz : ∀ τ ∈ (sbdry X 2 (single ((projMap S).comp (straightSimplex (u p₀))) 1)).support,
        Disjoint (projMap S '' O) (range τ) := by
      intro τ hτ
      rw [disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hmem
      exact range_subset_of_proj_ne S (hfaces r hr) τ hτ hmem rfl
    have hloc : ∀ y ∈ projMap S '' O, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧
        ∃ w : homologyAlong ℤ U 3, ∀ y' (hy : y' ∈ U),
          (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 3).hom w =
            ε p₀ • (μ.toFun y').val := by
      intro y _
      obtain ⟨U, hU, hyU, w, -, hw⟩ := μ.locally_consistent y
      exact ⟨U, hU, hyU, ε p₀ • w, fun y' hy' => by rw [map_zsmul, hw y' hy']⟩
    have h := relativeClass_eq_of_isPreconnected
      ((hpre.image _ (straightSimplex (u p₀)).continuous.continuousOn).image _
        (projMap S).continuous.continuousOn) hchart _ hz (μ := fun y => ε p₀ • (μ.toFun y).val) hloc
      ⟨p₀, hp₀O, rfl⟩ (hclass p₀) (y := S.proj q) ⟨q, hq, rfl⟩
    rw [key (u p₀) q (hfaces q hq), hsum q hq, mul_one] at h
    exact hμinj q h
  have hconn : PreconnectedSpace Hyperbolic.UpperHalfSpace := inferInstance
  refine ⟨ε origin, hε origin, fun v p hv => ?_⟩
  rw [key v p hv, hconst.apply_eq_of_preconnectedSpace p origin]

/-- **The exact local class.**  One sign `e` gives at every point `S.proj p` off the images of
the faces the class of the projection of every straight tetrahedron `v`, as `e` times the sum of
the signs with which the translates of `v` cover `p`, times the orientation. -/
theorem exists_sign_relativeClass_straightSimplex :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ (v : Fin 4 → Hyperbolic.UpperHalfSpace) (p : Hyperbolic.UpperHalfSpace),
        (∀ i t, S.proj (straightSimplex v (face 2 i t)) ≠ S.proj p) →
        relativeClass ({S.proj p}ᶜ : Set X) (single ((projMap S).comp (straightSimplex v)) 1) =
          (e * ∑ᶠ γ : S.Γ, coneSign (fun l => lorentzPoint (toOther (γ.1 (v l))))
            (lorentzPoint (toOther p))) • (μ.toFun (S.proj p)).val := by
  obtain ⟨e, he, h⟩ := exists_sign_relativeClass_straightSimplex_orientSign S μ
  obtain ⟨s, hs, hsign⟩ := exists_coneSign_lorentzPoint
  refine ⟨e * s, ?_, fun v p hv => ?_⟩
  · rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> simp
  · rw [h v p hv, finsum_congr fun γ : S.Γ => hsign (fun l => γ.1 (v l)) p]
    congr 1
    rcases hs with rfl | rfl <;> simp [finsum_neg_distrib]

/-- The reflection changes the sign of the determinant. -/
theorem vertexDet_reflection (v : Fin 4 → Hyperbolic.UpperHalfSpace) :
    vertexDet (fun l => reflection (v l)) = -vertexDet v := by
  have h : ∀ p, toHyperboloid (reflection p) =
      fun k => (![1, 1, -1, 1] : Fin 4 → ℝ) k * toHyperboloid p k := fun p => by
    funext k
    fin_cases k <;>
      simp [toHyperboloid, reflection_apply_z, reflection_apply_t, neg_div]
  simp only [vertexDet, h]
  refine (Matrix.det_mul_row _ (Matrix.of fun l => toHyperboloid (v l))).trans ?_
  simp [Fin.prod_univ_four]

/-- An isometry that multiplies the determinants by a positive number is a Möbius
transformation. -/
theorem mem_orientationPreserving_of_pos
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {d : ℝ} (hd : 0 < d)
    (hg : ∀ v : Fin 4 → Hyperbolic.UpperHalfSpace,
      vertexDet (fun l => g (v l)) = d * vertexDet v) :
    g ∈ orientationPreserving := by
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact ⟨A, hA.symm⟩
  exfalso
  obtain ⟨u, -, hu⟩ := exists_orientSign_eq_one origin univ_mem
  have hu0 : vertexDet u ≠ 0 := (orientSign_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)).1
  obtain ⟨a, hac, ha0, ha1⟩ := exists_path_to_one A
  set f : ℝ → ℝ := fun s => vertexDet fun l => moebius (a s) (reflection (u l))
  have hf : Continuous f := by
    refine Continuous.matrix_det (continuous_pi fun l => continuous_toHyperboloid.comp ?_)
    exact continuous_moebius_apply.comp
      (f := fun s => (a s, reflection (u l))) (hac.prodMk continuous_const)
  have hne : ∀ s, f s ≠ 0 := fun s => by
    obtain ⟨d', hd', hdet, -⟩ := exists_orientSign_isometry (moebius (a s))
    change vertexDet _ ≠ 0
    rw [hdet, vertexDet_reflection]
    exact mul_ne_zero hd' (neg_ne_zero.2 hu0)
  have h0 : f 0 = d * vertexDet u := by
    rw [← hg u]
    simp [f, ha0, hA, IsometryEquiv.mul_apply]
  have h1 : f 1 = -vertexDet u := by
    rw [← vertexDet_reflection u]
    simp [f, ha1]
  obtain ⟨s, -, hs⟩ : ∃ s ∈ uIcc (0 : ℝ) 1, f s = 0 := by
    refine intermediate_value_uIcc hf.continuousOn ?_
    rw [h0, h1, mem_uIcc]
    rcases lt_or_gt_of_ne hu0 with h | h
    · exact Or.inl ⟨(mul_neg_of_pos_of_neg hd h).le, by linarith⟩
    · exact Or.inr ⟨by linarith, (mul_pos hd h).le⟩
  exact hne s hs

include μ in
/-- **The group of a hyperbolic structure on an oriented manifold preserves orientation.** -/
theorem le_orientationPreserving_of_rOrientation : S.Γ ≤ orientationPreserving := by
  intro g hg
  obtain ⟨e, he, h⟩ := exists_sign_relativeClass_straightSimplex_orientSign S μ
  obtain ⟨d, hd, hdet, hsign⟩ := exists_orientSign_isometry g
  rcases lt_or_gt_of_ne hd with hneg | hpos
  swap
  · exact mem_orientationPreserving_of_pos hpos hdet
  exfalso
  set p := origin
  obtain ⟨u, hu, hinj, hμinj, -⟩ := exists_small_simplex S μ p
  obtain ⟨t₀, ht₀⟩ := mem_range_of_orientSign_ne_zero (v := u) (q := p)
    (by rw [hu]; exact one_ne_zero)
  have huniq : ∀ t, S.proj (straightSimplex u t) = S.proj p → straightSimplex u t = p := by
    intro t h'
    rw [← ht₀] at h'
    exact (hinj t t₀ h').trans ht₀
  have hfaces : ∀ i t, S.proj (straightSimplex u (face 2 i t)) ≠ S.proj p := fun i t h' =>
    avoidsFaces_of_orientSign_ne_zero (by rw [hu]; exact one_ne_zero) i t (huniq _ h')
  have hgp : S.proj (g p) = S.proj p := S.proj_apply_of_mem hg p
  have hfaces' : ∀ i t, S.proj (straightSimplex u (face 2 i t)) ≠ S.proj (g p) := fun i t h' =>
    hfaces i t (h'.trans hgp)
  have hsum : ∀ δ : S.Γ, ∑ᶠ γ : S.Γ, orientSign (fun l => γ.1 (u l)) (δ.1 p) =
      orientSign (fun l => δ.1 (u l)) (δ.1 p) := fun δ => by
    refine finsum_eq_single _ δ fun γ hγ => orientSign_eq_zero_of_notMem fun ⟨t, ht⟩ => hγ ?_
    rw [straightSimplex_apply, straightPoint_isometryEquiv] at ht
    have h' : straightSimplex u t = p := huniq t (by
      rw [straightSimplex_apply, ← S.proj_apply_of_mem γ.2, ht, S.proj_apply_of_mem δ.2])
    rw [straightSimplex_apply] at h'
    rw [h'] at ht
    have h'' : (δ.1⁻¹ * γ.1) p = p :=
      (congrArg (⇑(δ.1⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) ht).trans
        (IsometryEquiv.inv_apply_self _ _)
    exact Subtype.ext
      (inv_mul_eq_one.1 (S.free _ (S.Γ.mul_mem (S.Γ.inv_mem δ.2) γ.2) p h'')).symm
  have h1 := h u p hfaces
  have h2 := h u (g p) hfaces'
  rw [show (∑ᶠ γ : S.Γ, orientSign (fun l => γ.1 (u l)) p) = 1 from (hsum 1).trans hu] at h1
  rw [show (∑ᶠ γ : S.Γ, orientSign (fun l => γ.1 (u l)) (g p)) = -1 from (hsum ⟨g, hg⟩).trans (by
    rw [hsign, hu, sign_neg hneg]; rfl)] at h2
  rw [hgp] at h2
  have := hμinj (h1.symm.trans h2)
  rcases he with rfl | rfl <;> norm_num at this

end Manifold3.Straighten
