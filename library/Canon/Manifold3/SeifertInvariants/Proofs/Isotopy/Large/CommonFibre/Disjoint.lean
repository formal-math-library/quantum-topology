/-
Vertical tori without common points give a common fibre.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Charts
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CommonFibre.Crossing
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.LevelPosition.Moves

/-!
# Disjoint vertical tori

About a regular fibre of a second fibration on its vertical torus there is a tube that misses the
torus of the first, and outside it a system of bands that cuts into solid tori. The first torus
is injective on groups, so it lies in no solid torus: moved to meet the bands in essential
circles it meets one, which becomes a regular fibre of the second fibration and, having the fibre
class, one of the first.

## Main results

* `Manifold3.SeifertIsotopy.exists_isTube_disjoint`
* `Manifold3.SeifertIsotopy.TorusSystem.inter_frame_nonempty`
* `Manifold3.SeifertIsotopy.exists_hasCommonRegularFibre_of_frame`
-/

open Set Function Topology Metric FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [T2Space M]

omit [T2Space M] in
/-- A regular fibre that misses a closed set has a tube that misses it. -/
theorem exists_isTube_disjoint {S : SeifertFibration M} {K : Set M} (hK : IsClosed K) {x : M}
    (hx : S.fibreMk x ∈ S.regularPart) (hd : ∀ y, S.fibres x y → y ∉ K) :
    ∃ φ : ℂ × Circle → M, S.IsTube 0 1 φ ∧ Disjoint (range φ) K := by
  obtain ⟨φ, hφ, hφx⟩ := S.exists_isTube_one_of_mem_regularPart hx
  have hcore : ∀ w, φ (0, w) ∉ K := fun w => hd _ (S.fibres.trans
    (S.fibres.symm (S.fibreMk_eq_iff.1 hφx))
    ((hφ.rel_iff _ _).2 ⟨w, congrArg φ (by simp [tubeAct])⟩))
  obtain ⟨A, B, hA, -, hA0, hB, hAB⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℂ)))
    (isCompact_univ (X := Circle)) (hK.isOpen_compl.preimage hφ.isOpenEmbedding.continuous)
    (fun a ha => by
      obtain ⟨z, w⟩ := a
      obtain ⟨(rfl : z = 0), -⟩ := ha
      exact hcore w)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA 0 (hA0 rfl)
  refine ⟨φ ∘ Prod.map (discMap 0 ε) id,
    hφ.comp ((isOpenEmbedding_discMap 0 hε).prodMap IsOpenEmbedding.id) ?_,
    disjoint_left.2 ?_⟩
  · exact fun θ a => Prod.ext (discMap_mul (mul_zero _) a.1) rfl
  · rintro _ ⟨⟨z, w⟩, rfl⟩
    exact hAB (a := (discMap 0 ε z, w)) ⟨hball (discMap_mem_ball 0 hε _), hB trivial⟩

variable {S' : SeifertFibration M} {T : S'.FibredTube}

omit [T2Space M] in
/-- A homomorphism of the group of the torus to the integers is not injective. -/
theorem not_injective_map_torus_circle (f : C(Circle × Circle, Circle)) :
    ¬ Injective (FundamentalGroup.map f (1, 1)) := by
  intro hinj
  let e := Circle.fundamentalGroupEquiv (f (1, 1))
  let t : ℤ → ℤ → ℤ := fun a b =>
    Multiplicative.toAdd (e (FundamentalGroup.map f (1, 1) (torusClass (1, 1) a b)))
  have hlin : ∀ a b, t a b = a * t 1 0 + b * t 0 1 := fun a b => by
    have h : torusClass ((1, 1) : Circle × Circle) a b =
        torusClass (1, 1) 1 0 ^ a * torusClass (1, 1) 0 1 ^ b := by
      rw [torusClass_zpow, torusClass_zpow, torusClass_mul]
      simp
    simp only [t]
    rw [h, map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow,
      toAdd_zpow, smul_eq_mul, smul_eq_mul]
  have hzero : ∀ a b, t a b = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have h0 : torusClass ((1, 1) : Circle × Circle) a b = 1 := by
      refine hinj (e.injective ?_)
      rw [map_one, map_one]
      exact Multiplicative.toAdd.injective h
    have h1 := congrArg (fun z => torusEquiv (1 : Circle) (1 : Circle) z) h0
    rw [torusEquiv_torusClass ((1, 1) : Circle × Circle)] at h1
    replace h1 := h1.trans (map_one (torusEquiv (1 : Circle) (1 : Circle)))
    exact ⟨Multiplicative.ofAdd.injective ((congrArg Prod.fst h1).trans ofAdd_zero.symm),
      Multiplicative.ofAdd.injective ((congrArg Prod.snd h1).trans ofAdd_zero.symm)⟩
  have h := hzero (t 0 1) (-t 1 0) (by rw [hlin]; ring)
  exact one_ne_zero (hzero 1 0 (neg_eq_zero.1 h.2)).1

omit [T2Space M] in
/-- A torus that is injective on groups and misses the tube meets the frame. -/
theorem TorusSystem.inter_frame_nonempty (A : TorusSystem S' T) (ρ : C(Circle × Circle, M))
    (hinj : ∀ p, Injective (FundamentalGroup.map ρ p))
    (hd : Disjoint (range ρ) (range T.toFun)) : (A.frame ∩ range ρ).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hout : range ρ ⊆ ⋃ j, range (A.piece j).toFun := fun y hy =>
    A.cover fun h => disjoint_left.1 hd hy (image_subset_range _ _ h)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hout (mem_range_self (1, 1)))
  have hcl : ∀ k, IsClosed (range (A.piece k).toFun) := fun k =>
    (A.piece k).isClosedEmbedding.isClosed_range
  have hsub : range ρ ⊆ range (A.piece j).toFun := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range ρ.continuous)
      _ (⋃ k ∈ ({j}ᶜ : Set (Fin A.pieces)), range (A.piece k).toFun) (hcl j)
      ((toFinite _).isClosed_biUnion fun k _ => hcl k) (fun y hy => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hout hy)
        by_cases hkj : k = j
        · exact Or.inl (hkj ▸ hk)
        · exact Or.inr (mem_biUnion hkj hk))
      (eq_empty_of_forall_notMem fun y ⟨hy, h₁, h₂⟩ => by
        obtain ⟨k, hk, h₃⟩ := mem_iUnion₂.1 h₂
        exact notMem_empty y (hne ▸ ⟨A.inter_subset (Ne.symm hk) ⟨h₁, h₃⟩, hy⟩ : y ∈ (∅ : Set M)))
      with h | h
    · exact h
    · obtain ⟨k, hk, h₃⟩ := mem_iUnion₂.1 (h (mem_range_self (1, 1)))
      exact absurd (hne ▸ ⟨A.inter_subset (Ne.symm hk) ⟨hj, h₃⟩, mem_range_self _⟩ :
        ρ (1, 1) ∈ (∅ : Set M)) (notMem_empty _)
  set V := A.piece j
  let e := V.isClosedEmbedding.isEmbedding.toHomeomorph
  let g : C(Circle × Circle, closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun u => e.symm ⟨ρ u, hsub (mem_range_self u)⟩,
      e.symm.continuous.comp (ρ.continuous.subtype_mk _)⟩
  have hg : (⟨V.toFun, V.isClosedEmbedding.continuous⟩ : C(_, M)).comp g = ρ :=
    ContinuousMap.ext fun u => congrArg Subtype.val
      (e.apply_symm_apply ⟨ρ u, hsub (mem_range_self u)⟩)
  let core : C(Circle, M) := ⟨fun z => V.toFun (⟨0, by simp⟩, z),
    V.isClosedEmbedding.continuous.comp (by fun_prop)⟩
  let sn : C(closedBall (0 : ℂ) 1 × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  have hmem : ∀ q : I × (Circle × Circle),
      (1 - (q.1 : ℝ)) • ((g q.2).1 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 q.1.2.2)]
    exact mul_le_one₀ (by linarith [q.1.2.1]) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (g q.2).1.2)
  have hhom : ρ.Homotopic (core.comp (sn.comp g)) := by
    rw [← hg]
    exact ⟨{
      toFun := fun q => V.toFun (⟨_, hmem q⟩, (g q.2).2)
      continuous_toFun := V.isClosedEmbedding.continuous.comp (Continuous.prodMk
        (Continuous.subtype_mk (by fun_prop) _) (by fun_prop))
      map_zero_left := fun u => by simp
      map_one_left := fun u => by simp [core, sn] }⟩
  exact not_injective_map_torus_circle (sn.comp g)
    (Canon.fundamentalGroup_map_injective_of_comp
      (Canon.fundamentalGroup_map_injective_of_homotopic hhom (hinj _)))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

omit [T2Space M] in
/-- The levels of the bands between the rims are regular fibres. -/
theorem TorusSystem.mem_regularPart_level (A : TorusSystem S' T) (i : Fin A.annuli) {t : I}
    (h0 : t ≠ 0) (h1 : t ≠ 1) {y : M} (hy : y ∈ A.level i t) :
    S'.fibreMk y ∈ S'.regularPart := by
  obtain ⟨s, rfl⟩ : t ∈ range openUnit := range_openUnit.ge ⟨h0, h1⟩
  let κ : ℂ × Circle ≃ₜ (Circle × ℝ) × ℝ :=
    ((Complex.equivRealProdCLM.toHomeomorph.prodCongr (Homeomorph.refl Circle)).trans
      (Homeomorph.prodComm _ _)).trans (Homeomorph.prodAssoc Circle ℝ ℝ).symm
  let φ : ℂ × Circle → M := openBand (A.band i) ∘ κ
  have hφ : S'.IsTube 0 1 φ := by
    refine ⟨(isOpenEmbedding_openBand T (A.isBand_band i)).1.comp κ.isOpenEmbedding,
      isCoprime_zero_left.2 (by simp), one_ne_zero, fun a x => ?_⟩
    obtain ⟨b, hb⟩ := A.fibre_band i (openUnit a.1.re) a.1.im
    have hz : ∀ w, φ (a.1, w) = A.band i ((w, openUnit a.1.re), a.1.im) := fun w => rfl
    have hab : S'.fibres (φ a) b := (Set.ext_iff.1 hb _).1 ⟨a.2, (hz a.2).symm⟩
    constructor
    · intro h
      obtain ⟨z, hzx⟩ := (Set.ext_iff.1 hb x).2 (S'.fibres.trans (S'.fibres.symm h) hab)
      refine ⟨z / a.2, hzx.symm.trans ((hz z).symm.trans (congrArg φ ?_))⟩
      simp [tubeAct]
    · rintro ⟨θ, rfl⟩
      refine S'.fibres.trans hab (S'.fibres.symm ((Set.ext_iff.1 hb _).1 ⟨θ * a.2, ?_⟩))
      rw [show tubeAct 0 1 θ a = (a.1, θ * a.2) by simp [tubeAct]]
      exact (hz _).symm
  obtain ⟨z, rfl⟩ := hy
  have hmem : φ ((⟨s, 0⟩ : ℂ), z) = A.band i ((z, openUnit s), 0) := rfl
  show S'.fibreMk (φ ((⟨s, 0⟩ : ℂ), z)) ∈ _
  exact hφ.mem_regularPart _

/-- **A frame.** A vertical torus that meets the frame of a system of the second fibration in an
essential circle off the tube gives isotopic fibrations with a common regular fibre, when the
fibre classes agree up to sign. -/
theorem exists_hasCommonRegularFibre_of_frame (hM : TopManifold.boundary 3 M = ∅)
    {S : SeifertFibration M} {τ : C(Circle × Circle, M)} (hτ : IsVerticalTorus S τ)
    (hclass : ∀ {x : M} {d d' : FundamentalGroup M x},
      IsFibreClass S d → IsFibreClass S' d' → d' = d ∨ d' = d⁻¹)
    (A : TorusSystem S' T) {h : M ≃ₜ M} (hh : Canon.IsIsotopicToIdRel (range T.toFun) h)
    (hd : Disjoint (range τ) (range T.toFun)) (γ : C(Circle, M)) (hγ : Injective γ)
    (hγA : range γ ⊆ A.frame) (hγτ : range γ ⊆ h '' range τ)
    (hγn : ∀ k : C(Circle, A.frame), (∀ u, (k u : M) = γ u) → ¬ k.Nullhomotopic)
    (hγn' : ∀ k : C(Circle, Circle × Circle), (∀ u, h (τ (k u)) = γ u) → ¬ k.Nullhomotopic) :
    ∃ R R' : SeifertFibration M,
      R.IsotopicTo S ∧ R'.IsotopicTo S' ∧ HasCommonRegularFibre R R' := by
  set τ' : C(Circle × Circle, M) := (h : C(M, M)).comp τ
  have hτ' : IsVerticalTorus (S.map h) τ' := hτ.map h
  have hhom : τ.Homotopic τ' := homotopic_comp_of_isIsotopicToIdRel hh τ
  have hoff : ∀ u, γ u ∉ range T.toFun := fun u hu => by
    obtain ⟨y, hy, hyu⟩ := hγτ (mem_range_self u)
    have hfix : h (γ u) = γ u := apply_of_isIsotopicToIdRel hh hu
    exact disjoint_left.1 hd hy (h.injective (hyu.trans hfix.symm) ▸ hu)
  -- on the frame
  obtain ⟨g, hg, -, hgl⟩ := A.exists_level_move (fun _ : Fin 1 => γ) (fun _ => hγ)
    (fun _ => range_subset_iff.2 fun u => ⟨hγA (mem_range_self u), hoff u⟩)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) fun _ => hγn
  obtain ⟨i, t, ht0, ht1, hgt⟩ := hgl 0
  -- on the torus
  let e := (τ'.continuous.isClosedEmbedding hτ'.injective).isEmbedding.toHomeomorph
  have hmem : ∀ u, γ u ∈ range τ' := fun u => by
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hγτ (mem_range_self u)
    exact ⟨p, hp⟩
  let a : C(Circle, Circle × Circle) :=
    ⟨fun u => e.symm ⟨γ u, hmem u⟩, e.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  have ha : τ'.comp a = γ := ContinuousMap.ext fun u =>
    congrArg Subtype.val (e.apply_symm_apply ⟨γ u, hmem u⟩)
  have hgγ : IsFibreClass S' (FundamentalGroup.map (τ'.comp a) 1 (Circle.positiveGenerator 1)) := by
    rw [ha]
    have hcls : IsFibreClass S'
        (FundamentalGroup.map ((g : C(M, M)).comp γ) 1 (Circle.positiveGenerator 1)) := by
      rw [← mapOfEq_rfl ((g : C(M, M)).comp γ)]
      refine exists_isFibreClass_circle _ (g.injective.comp hγ) (fun u => ?_)
        (A.mem_regularPart_level i ht0 ht1 (hgt.le (mem_image_of_mem g (mem_range_self 1))))
      obtain ⟨b, hb⟩ := A.fibre_band i t 0
      refine S'.fibreMk_eq_iff.2 (S'.fibres.trans
        ((Set.ext_iff.1 hb _).1 (hgt.le (mem_image_of_mem g (mem_range_self u))))
        (S'.fibres.symm ((Set.ext_iff.1 hb _).1
          (hgt.le (mem_image_of_mem g (mem_range_self 1))))))
    obtain ⟨H⟩ := homotopic_comp_of_isIsotopicToIdRel hg γ
    rw [map_eq_mulEquivOfPath_evalAt H.symm]
    exact hcls.mulEquivOfPath hM _
  have hS : IsFibreClass S (FundamentalGroup.map τ' (a 1) (torusClass (a 1) 0 1)) := by
    rw [← mapOfEq_rfl τ']
    exact hτ.isFibreClass_of_homotopic hM hhom (a 1) rfl
  have hS' : IsFibreClass S' (FundamentalGroup.map τ' (a 1) (circleClass a)) := by
    rw [← map_positiveGenerator_one, ← Canon.fundamentalGroup_map_comp_apply]
    exact hgγ
  have hdeg : Circle.degree (ContinuousMap.fst.comp a) = 0 := by
    have key : ∀ m : ℤ, circleClass a = torusClass (a 1) 0 m →
        Circle.degree (ContinuousMap.fst.comp a) = 0 := fun m hm => by
      rw [circleClass_eq_torusClass] at hm
      have := congrArg (fun z => (torusEquiv (a 1).1 (a 1).2 z).1) hm
      simpa [torusEquiv_torusClass] using this
    rcases hclass hS hS' with he | he
    · exact key 1 (hτ'.injective_map _ he)
    · refine key (-1) (hτ'.injective_map _ (he.trans ?_))
      rw [← map_inv, ← zpow_neg_one, torusClass_zpow]
      simp
  obtain ⟨R, hR, hRL, hRreg⟩ := hτ'.exists_fibre_of_degree_fst_eq_zero a
    (fun u v huv => hγ (by rw [← ha]; exact congrArg τ' huv))
    (hγn' a fun u => DFunLike.congr_fun ha u) hdeg
  have hrange : τ' '' range a = range γ := by rw [← range_comp, ← ContinuousMap.coe_comp, ha]
  have hLimg : g.symm '' A.level i t = range γ := by
    rw [← hgt, ← image_comp, g.symm_comp_self, image_id]
  refine ⟨R, S'.map g.symm, hR.trans (isotopicTo_map hh), isotopicTo_map hg.symm,
    hasCommonRegularFibre_of_mem_classes (L := range γ) (hrange ▸ hRL)
      (hLimg ▸ image_mem_classes_map g.symm (A.fibre_band i t 0)) (hrange ▸ hRreg)
      fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hLimg.ge hx
  exact fibreMk_mem_regularPart_of_iff _ (fibres_map_iff S' g.symm)
    (A.mem_regularPart_level i ht0 ht1 hy)

end Manifold3.SeifertIsotopy

end
