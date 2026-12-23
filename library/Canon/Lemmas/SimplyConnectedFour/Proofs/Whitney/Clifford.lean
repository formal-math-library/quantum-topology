/-
Framed spheres dual to Whitney discs.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.WhitneyMove
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordCaps

/-!
# Clifford spheres

For Whitney discs over a simply connected open set the Clifford tori at their corners, capped
twice by pushed meridian discs, are framed immersed spheres in a compact part of the set, dual to
the discs, with vanishing intersection and self-intersection numbers.

## Main results

* `SimplyConnectedFour.exists_cliffordSpheres`: the spheres.
-/

open Set Function Filter Topology Metric Module Manifold Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-! ### Reversing a capped torus -/

/-- The first factor conjugated where `b` holds. -/
private def twist (b : Bool) : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  (bif b then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)

/-- The twist keeps the capped torus. -/
private theorem twist_mem_cappedTorus (b : Bool) {w : ℂ × ℂ} (hw : w ∈ cappedTorus) :
    twist b w ∈ cappedTorus := by
  cases b
  · exact hw
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, h2⟩
    show starRingEnd ℂ w.1 ∈ sphere (0 : ℂ) 1
    rwa [mem_sphere_zero_iff_norm, RCLike.norm_conj, ← mem_sphere_zero_iff_norm]
  · exact Or.inr ⟨by show starRingEnd ℂ w.1 = -1; rw [show w.1 = -1 from h1]; simp, h2⟩

/-- The twist is an involution. -/
private theorem twist_twist (b : Bool) (w : ℂ × ℂ) : twist b (twist b w) = w := by
  cases b <;> simp [twist]

/-- The cap is fixed by the twist. -/
private theorem twist_neg_one (b : Bool) (q : ℂ) : twist b (-1, q) = (-1, q) := by
  cases b <;> simp [twist]

/-- The point over `(1, 1)` is fixed by the twist. -/
private theorem twist_one (b : Bool) : twist b (1, 1) = (1, 1) := by
  cases b <;> simp [twist]

/-- On the half sphere the twist is conjugation. -/
private theorem twist_eastBranch (b : Bool) (w : ℂ) :
    twist b (eastBranch w 0) = eastBranch (bif b then Complex.conjCLE w else w) 0 := by
  cases b
  · rfl
  refine Prod.ext ?_ ?_
  · simp [twist, eastBranch, ← Complex.exp_conj, Complex.normSq_conj, neg_div]
  · simp [twist, eastBranch, Complex.normSq_conj]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {κ : Type*} {f : κ → EuclideanSpace ℝ (Fin 2) → M}
  {Γ : κ → ℂ × ℂ → M}

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- A map of the system is differentiable along the half sphere. -/
private theorem mdifferentiableAt_eastMap (h : IsCliffordSystem f Γ) (k : κ) (w : ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) (eastMap (Γ k)) w :=
  ((h.isLocalDiffeomorphAt k _ (Or.inl (eastBranch_zero_mem w))).contMDiffAt.mdifferentiableAt
    (by simp)).comp w ((contDiff_eastBranch.comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) w).mdifferentiableAt

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- **A system with some tori reversed** is a system. -/
private theorem IsCliffordSystem.comp_twist (h : IsCliffordSystem f Γ) (b : κ → Bool) :
    IsCliffordSystem f fun k => Γ k ∘ twist (b k) := by
  have hcap : ∀ k, capMap (Γ k ∘ twist (b k)) = capMap (Γ k) := fun k =>
    funext fun z => congrArg (Γ k) (twist_neg_one _ _)
  have hback : ∀ k (w : ℂ × ℂ) (r : ℝ), ((twist (b k) w).1 = -1 ∧ ‖(twist (b k) w).2‖ < r) →
      w.1 = -1 ∧ ‖w.2‖ < r := fun k w r hw => by
    have hq : twist (b k) w = (-1, (twist (b k) w).2) := Prod.ext hw.1 rfl
    have h' := congrArg (twist (b k)) hq
    rw [twist_twist, twist_neg_one] at h'
    exact ⟨congrArg Prod.fst h', by rw [congrArg Prod.snd h']; exact hw.2⟩
  refine
    { isLocalDiffeomorphAt := fun k w hw => IsLocalDiffeomorphAt.comp _ _
        ((twist (b k)).toDiffeomorph.isLocalDiffeomorph w)
        (h.isLocalDiffeomorphAt k _ (twist_mem_cappedTorus _ hw))
      meeting := fun k l w hw w' hw' he => ?_
      transverse := fun k l z z' hne he => by
        simp only [hcap] at he ⊢
        exact h.transverse k l z z' hne he
      not_triple := fun k => by
        simp only [hcap]
        exact h.not_triple k
      smooth_disc := h.smooth_disc
      disc_meeting := fun k l a w hw he => ?_
      transverse_cap := fun k l a z he => by
        simp only [hcap] at he ⊢
        exact h.transverse_cap k l a z he
      transverse_east := fun k l a he => ?_ }
  · rcases h.meeting k l _ (twist_mem_cappedTorus _ hw) _ (twist_mem_cappedTorus _ hw') he with
      ⟨rfl, h'⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨rfl, (twist _).injective h'⟩
    · exact Or.inr ⟨hback k w 1 h1, hback l w' 1 h2⟩
  · rcases h.disc_meeting k l a _ (twist_mem_cappedTorus _ hw) he with h' | h'
    · exact Or.inl ((twist _).injective (h'.trans (twist_one _).symm))
    · exact Or.inr (hback k w 1 h')
  · rcases Bool.eq_false_or_eq_true (b k) with hb | hb
    swap
    · simp only [hb] at he ⊢
      exact h.transverse_east k l a he
    · have heq : eastMap (Γ k ∘ twist (b k)) = eastMap (Γ k) ∘ Complex.conjCLE := funext fun w => by
        show Γ k (twist (b k) (eastBranch w 0)) = _
        rw [hb, twist_eastBranch]
        rfl
      rw [heq] at he ⊢
      have hs := h.transverse_east k l a (he.trans (congrArg (eastMap (Γ k)) (map_zero _)))
      intro v
      obtain ⟨⟨u, u'⟩, hu⟩ := hs v
      refine ⟨(u, Complex.conjCLE u'), Eq.trans ?_ hu⟩
      refine congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 4) => x + y) rfl ?_
      show mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (eastMap (Γ k) ∘ Complex.conjCLE) 0 (Complex.conjCLE u') = _
      rw [mfderiv_comp (0 : ℂ) (mdifferentiableAt_eastMap h k _)
        Complex.conjCLE.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        Complex.conjCLE.fderiv, map_zero]
      exact congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (eastMap (Γ k)) 0) (Complex.conj_conj u')

/-- Conjugation reverses the plane. -/
private theorem preservesAt_neg_conj (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    o.PreservesAt (-o) Complex.conjCLE 0 := by
  rw [Manifold.Orientation.preservesAt_iff_carriesOrientation, mfderiv_eq_fderiv,
    Complex.conjCLE.fderiv, map_zero]
  let w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) := o.toFun 0
  refine (carriesOrientation_iff_sign_det (E := ℂ) w w (-w) (Complex.conjCLE : ℂ →L[ℝ] ℂ)).2 ?_
  have hd : LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := Complex.det_conjAe
  rw [ite_neg_eq_orientation, if_pos rfl, hd, sign_neg (by norm_num : (-1 : ℝ) < 0), one_mul]

/-- **Reversing a torus changes the sign** of the meeting over `(1, 1)`. -/
private theorem intersectionSign_twist (h : IsCliffordSystem f Γ) (k l : κ) (b : Bool)
    (oT : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (o : Manifold.Orientation (𝓡∂ 4) M)
    (a : EuclideanSpace ℝ (Fin 2)) :
    intersectionSign (Manifold.Orientation.euclidean 2) oT o (f k) (eastMap (Γ l ∘ twist b)) a 0 =
      (bif b then -1 else 1) *
        intersectionSign (Manifold.Orientation.euclidean 2) oT o (f k) (eastMap (Γ l)) a 0 := by
  cases b
  · exact (one_mul _).symm
  have heq : eastMap (Γ l ∘ twist true) = eastMap (Γ l) ∘ Complex.conjCLE := funext fun w => by
    show Γ l (twist true (eastBranch w 0)) = _
    rw [twist_eastBranch]
    rfl
  rw [heq, show f k = f k ∘ id from rfl, DiscEmbedding.intersectionSign_comp o
    (Manifold.Orientation.preservesAt_id _ a) (preservesAt_neg_conj oT) mdifferentiableAt_id
    Complex.conjCLE.differentiableAt.mdifferentiableAt
    ((h.smooth_disc k).mdifferentiableAt one_ne_zero) (mdifferentiableAt_eastMap h l _),
    intersectionSign_neg_right, map_zero]
  simp

/-! ### The spheres -/

variable {X : ClosedFour} {S : Set X.carrier}

/-- The open disc of a model meets a compact part of the set in a compact part of the plane. -/
private theorem isCompact_preimage_modelDisc {F G : SphereModel → X.carrier}
    {Φ : ℂ × ℂ → X.carrier} {U N : Set (ℂ × ℂ)} (hΦ : IsFullModel S F G Φ U N) {C : Set X.carrier}
    (hC : IsCompact C) (hCS : C ⊆ S) : IsCompact (modelDisc Φ ⁻¹' C) := by
  set D := whitneyDisc ∩ (fun x : ℂ => Φ (x, 0)) ⁻¹' C with hD
  have hDc : IsCompact D := by
    refine DiscEmbedding.isCompact_whitneyDisc.of_isClosed_subset ?_ inter_subset_left
    refine ContinuousOn.preimage_isClosed_of_isClosed (fun x hx => ?_)
      DiscEmbedding.isCompact_whitneyDisc.isClosed hC.isClosed
    have hmem : ((x, 0) : ℂ × ℂ) ∈ N := hΦ.disc_subset (mk_mem_prod hx (mem_singleton 0))
    exact (((hΦ.isLocalDiffeomorphAt _ hmem).contMDiffAt.continuousAt).comp
      (f := fun x : ℂ => ((x, 0) : ℂ × ℂ)) (by fun_prop)).continuousWithinAt
  have hDi : D ⊆ whitneyInterior := fun x hx =>
    (mem_edge_or_mem_interior hx.1).resolve_left fun he =>
      (hΦ.mem_iff _ (hΦ.disc_subset (mk_mem_prod hx.1 (mem_singleton 0)))).1 (hCS hx.2)
        (edge_subset_sheets (mk_mem_prod he (mem_singleton 0)))
  have hc : ContinuousOn (fun x => Complex.orthonormalBasisOneI.repr (discCoordinate x)) D :=
    fun x hx => (Complex.orthonormalBasisOneI.repr.continuous.continuousAt.comp
      (contDiffAt_discCoordinate (hDi hx)).continuousAt).continuousWithinAt
  convert hDc.image_of_continuousOn hc
  refine Subset.antisymm (fun v hv => ⟨_, ⟨whitneyInterior_subset (discPoint_mem _), hv⟩, ?_⟩) ?_
  · exact (congrArg Complex.orthonormalBasisOneI.repr (discCoordinate_discPoint _)).trans
      (Complex.orthonormalBasisOneI.repr.apply_symm_apply v)
  · rintro _ ⟨x, hx, rfl⟩
    show Φ (discPoint (Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr (discCoordinate x))), 0) ∈ C
    rw [LinearIsometryEquiv.symm_apply_apply, discPoint_discCoordinate (hDi hx)]
    exact hx.2

variable {κ : Type} [Finite κ] {F G : κ → SphereModel → X.carrier} {Φ : κ → ℂ × ℂ → X.carrier}
  {U N : κ → Set (ℂ × ℂ)}

/-- **Clifford spheres**: framed immersed spheres in a compact part of the set, dual to the discs,
with vanishing intersection and self-intersection numbers. -/
theorem exists_cliffordSpheres [DecidableEq κ] (hS : IsOpen S) [SimplyConnectedSpace ↥S]
    (hΦ : ∀ k, IsGenericModel S (F k) (G k) (Φ k) (U k) (N k))
    (hdisj : Pairwise (Disjoint on fun k => Φ k '' U k))
    (hgood : ∀ k, ∀ z ∈ U k, z ∈ sheet' → z ∉ sheet →
      IsSpinOn X.orientation S → IsSpinNear X S (Φ k z)) :
    ∃ (g : κ → Manifold.FramedImmersedSphere X.carrier) (C : Set X.carrier),
      IsCompact C ∧ C ⊆ S ∧ (∀ k p, (g k).toFun p ∈ C) ∧
      (∀ k l, (g l).HasIntersectionNumber X.orientation (Manifold.Orientation.euclidean 2)
        (modelDisc (Φ k)) (if k = l then 1 else 0)) ∧
      (∀ k l, (g l).HasIntersectionNumber X.orientation (Manifold.sphereOrientation 2)
        (g k).core 0) ∧
      ∀ k, Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) X.orientation
        (g k).core = 0 := by
  obtain ⟨Γ₀, ρ, hρ0, hρ, hsys, hΓS, huniq, honly⟩ :=
    exists_cappedTori hS (fun k => (hΦ k).toIsFullModel) hdisj hgood
  have hK : IsCompact (⋃ k, Γ₀ k '' cappedTorus) := isCompact_iUnion fun k =>
    isCompact_cappedTorus.image_of_continuousOn fun w hw =>
      (hsys.isLocalDiffeomorphAt k w hw).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨C, hC, hKC, hCS⟩ :=
    exists_compact_between hK hS (iUnion_subset fun k => (hΓS k).image_subset)
  obtain ⟨Γ, hΓ, hΓC, hfix⟩ := hsys.exists_generic hρ (C := C)
    fun k w hw => hKC (mem_iUnion.2 ⟨k, mem_image_of_mem _ hw⟩)
  obtain ⟨oT₀, hoT₀⟩ := exists_preserves_eastPoint
  choose v hv hvu using huniq
  set o₂ := Manifold.Orientation.euclidean 2 with ho₂
  let sgn : κ → ℤ := fun k =>
    intersectionSign o₂ oT₀ X.orientation (modelDisc (Φ k)) (eastMap (Γ k)) (v k) 0
  let b : κ → Bool := fun k => decide (sgn k = -1)
  have hsys' := hΓ.comp_twist b
  have h0 : eastBranch 0 0 = ((1 : ℂ), (1 : ℂ)) := by simp [eastBranch, Complex.ext_iff]
  have heast : ∀ k, eastMap (Γ k) 0 = Γ₀ k (1, 1) := fun k => by
    rw [← (hfix k).2, eastMap, h0]
  have hsgn : ∀ k, intersectionSign o₂ oT₀ X.orientation (modelDisc (Φ k))
      (eastMap (Γ k ∘ twist (b k))) (v k) 0 = 1 := fun k => by
    rw [intersectionSign_twist hΓ k k (b k) oT₀ X.orientation (v k)]
    have hm : modelDisc (Φ k) (v k) = eastMap (Γ k) 0 := (hv k).trans (heast k).symm
    have hne : sgn k ≠ 0 := intersectionSign_ne_zero_iff.2 ⟨hm,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Complex.finrank_real_complex])).2 (hΓ.transverse_east k k (v k) hm),
      hΓ.transverse_east k k (v k) hm⟩
    show (bif decide (sgn k = -1) then (-1 : ℤ) else 1) * sgn k = 1
    rcases intersectionSign_mem o₂ oT₀ X.orientation (modelDisc (Φ k)) (eastMap (Γ k)) (v k) 0
      with e | e | e
    · simp [show sgn k = 1 from e]
    · simp [show sgn k = -1 from e]
    · exact absurd e hne
  have hcount : ∀ k l, ∀ oT : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
      oT.Preserves (sphereOrientation 2) eastPoint →
      ∑ᶠ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain,
        intersectionSign o₂ oT X.orientation (modelDisc (Φ k)) (eastMap (Γ l ∘ twist (b l)))
          p.1 p.2 = if k = l then 1 else 0 := fun k l oT hoT => by
    obtain rfl : oT = oT₀ :=
      (Manifold.Orientation.eq_comap_of_preserves (contMDiff_eastPoint.of_le (by simp))
        bijective_mfderiv_eastPoint hoT).trans
        (Manifold.Orientation.eq_comap_of_preserves (contMDiff_eastPoint.of_le (by simp))
          bijective_mfderiv_eastPoint hoT₀).symm
    have honly' : ∀ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain,
        intersectionSign o₂ oT X.orientation (modelDisc (Φ k)) (eastMap (Γ l ∘ twist (b l)))
          p.1 p.2 ≠ 0 → k = l ∧ p = (v l, 0) := fun p hp hne => by
      have he : modelDisc (Φ k) p.1 = (Γ l ∘ twist (b l)) (eastBranch p.2 0) :=
        (intersectionSign_ne_zero_iff.1 hne).1
      have hT := eastBranch_zero_mem p.2
      rcases hsys'.disc_meeting l k p.1 _ (Or.inl hT) he with h1 | h1
      · rw [h1, Function.comp_apply, twist_one, (hfix l).2] at he
        obtain rfl := honly l k p.1 he
        exact ⟨rfl, Prod.ext (hvu k p.1 he) (eq_zero_of_eastBranch_eq hp.2 h1)⟩
      · exact absurd h1.2 (by rw [mem_sphere_zero_iff_norm.1 hT.2]; exact lt_irrefl 1)
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, finsum_mem_def, finsum_eq_single _ (v k, 0) fun p hp =>
        indicator_apply_eq_zero.2 fun hmem => by_contra fun hne => hp (honly' p hmem hne).2,
        indicator_of_mem (show (v k, (0 : ℂ)) ∈
          (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain from
            ⟨trivial, by simp [eastDomain]⟩)]
      exact hsgn k
    · rw [if_neg hkl]
      exact finsum_mem_eq_zero_of_forall_eq_zero fun p hp =>
        by_contra fun hne => hkl (honly' p hp hne).1
  obtain ⟨g, hgC, h1, h2, h3⟩ := hsys'.exists_spheres
    (fun _ => BoundarylessManifold.isInteriorPoint) X.orientation
    (fun k w hw => hΓC k (twist_mem_cappedTorus _ hw))
    (fun l => isCompact_preimage_modelDisc (hΦ l).toIsFullModel hC hCS)
    (fun k l => if k = l then 1 else 0) hcount
  exact ⟨g, C, hC, hCS, hgC, h1, h2, h3⟩

end SimplyConnectedFour
