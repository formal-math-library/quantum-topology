import Canon.Other.Proofs.Lemmas.Manifold.Casson.HandlebodyMeeting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SplittingGroup
import Canon.Other.Proofs.Manifold.Casson.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The words of a marking of a homology sphere

The surface carries every loop of each handlebody, so the words of a marking generate and satisfy
the surface relation. By the theorem of van Kampen the space has the homology presented by the
homology matrix, so that matrix is invertible for a homology sphere, and for a simply connected
one no irreducible representation extends to both handlebodies.

## Main results

* `Canon.HeegaardMarking.isSplittingPair`
* `Canon.HeegaardMarking.disjoint_handlebodyImage`
-/

noncomputable section

open Set Topology
open scoped Manifold unitInterval

namespace Canon

namespace IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g : ℕ}
  {U V : Set M}

/-- The surface carries every loop of the first handlebody: that retracts into its bottom. -/
theorem map_inclusion_surjective (h : IsHeegaardSplitting g U V) (x : ↥(U ∩ V)) :
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
        C(↥(U ∩ V), U)) x) := by
  obtain ⟨e⟩ := h.isHandlebody_left
  let flat : standardHandlebody g → standardHandlebody g := fun q =>
    ⟨(q.1.1, 0), q.2.1, le_rfl, zero_le_one⟩
  have hflat : ∀ u : U, (e.symm (flat (e u)) : M) ∈ U ∩ V := fun u => by
    refine h.inter_eq_boundary_left.subset (mem_image_of_mem _ ?_)
    rw [← image_manifoldBoundary e.symm]
    exact mem_image_of_mem _ (bottom_mem_manifoldBoundary _ rfl)
  let r : C(U, ↥(U ∩ V)) :=
    ⟨fun u => ⟨e.symm (flat (e u)), hflat u⟩,
      (continuous_subtype_val.comp (e.symm.continuous.comp
        (((continuous_fst.comp (continuous_subtype_val.comp e.continuous)).prodMk
          continuous_const).subtype_mk _))).subtype_mk _⟩
  -- the base point moved to the bottom
  let b : ↥(U ∩ V) := r (Set.inclusion inter_subset_left x)
  have hb : (e (Set.inclusion inter_subset_left b)).1.2 = 0 := by
    show (e ⟨(e.symm (flat _) : M), _⟩).1.2 = 0
    rw [Subtype.coe_eta, e.apply_symm_apply]
  let H : C(I × U, U) :=
    ⟨fun p => e.symm ⟨((e p.2).1.1, p.1 * (e p.2).1.2), (e p.2).2.1,
      mul_nonneg p.1.2.1 (e p.2).2.2.1, mul_le_one₀ p.1.2.2 (e p.2).2.2.1 (e p.2).2.2.2⟩, by
      refine e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
      exact (continuous_fst.comp (continuous_subtype_val.comp (e.continuous.comp
        continuous_snd))).prodMk ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_snd.comp (continuous_subtype_val.comp (e.continuous.comp continuous_snd))))⟩
  have hH0 : ∀ u, H (0, u) = Set.inclusion inter_subset_left (r u) := fun u => Subtype.ext (by
    show (e.symm _ : M) = e.symm (flat (e u))
    simp [flat])
  have hH1 : ∀ u, H (1, u) = u := fun u => e.injective (by
    show e (e.symm _) = _
    rw [e.apply_symm_apply]
    exact Subtype.ext (by simp))
  have hHb : ∀ t, H (t, Set.inclusion inter_subset_left b) = Set.inclusion inter_subset_left b :=
    fun t => e.injective (by
      show e (e.symm _) = _
      rw [e.apply_symm_apply]
      exact Subtype.ext (Prod.ext rfl (by simp [hb])))
  have hrb : r (Set.inclusion inter_subset_left b) = b :=
    Set.inclusion_injective inter_subset_left
      ((hH0 (Set.inclusion inter_subset_left b)).symm.trans (hHb 0))
  obtain ⟨s⟩ : Nonempty (Path b x) := by
    have := isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_inter
    exact ⟨PathConnectedSpace.somePath b x⟩
  let ι : C(↥(U ∩ V), U) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  intro z
  induction z using Path.Homotopic.Quotient.ind with | mk γ =>
  let s' : Path (ι b) (ι x) := s.map ι.continuous
  let δ : Path (ι b) (ι b) := (s'.trans γ).trans s'.symm
  let δ' : Path b b := (δ.map r.continuous).cast hrb.symm hrb.symm
  have hδ : δ.Homotopic (δ'.map ι.continuous) := Path.Homotopic.symm ⟨{
    toFun := fun p => H (p.1, δ p.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun t => hH0 (δ t)
    map_one_left := fun t => hH1 (δ t)
    prop' := fun t y hy => by
      rcases hy with rfl | rfl <;> simp [δ', hHb, ι] }⟩
  refine ⟨FundamentalGroup.fromPath (.mk ((s.symm.trans δ').trans s)), ?_⟩
  show Path.Homotopic.Quotient.mk (((s.symm.trans δ').trans s).map ι.continuous) =
    Path.Homotopic.Quotient.mk γ
  rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.eq.2 hδ, ← Path.map_symm]
  simp only [δ, s', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end IsHeegaardSplitting

namespace HeegaardMarking

open CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M}

/-- The map of the surface group to the free group of the first handlebody, on words. -/
theorem lift_leftWord (m : HeegaardMarking o g U V) :
    FreeGroup.lift m.leftWord = (m.freeLeft.symm.toMonoidHom.comp (FundamentalGroup.map
      ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ m.base)).comp
      (FreeGroup.lift fun p : Fin g × Fin 2 => ![m.a p.1, m.b p.1] p.2) :=
  FreeGroup.ext_hom _ _ fun j => by simp [leftWord]

/-- The map of the surface group to the free group of the second handlebody, on words. -/
theorem lift_rightWord (m : HeegaardMarking o g U V) :
    FreeGroup.lift m.rightWord = (m.freeRight.symm.toMonoidHom.comp (FundamentalGroup.map
      ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ m.base)).comp
      (FreeGroup.lift fun p : Fin g × Fin 2 => ![m.a p.1, m.b p.1] p.2) :=
  FreeGroup.ext_hom _ _ fun j => by simp [rightWord]

/-- The words of the first handlebody satisfy the relation of the surface. -/
theorem lift_leftWord_orientableWord (m : HeegaardMarking o g U V) :
    FreeGroup.lift m.leftWord (SurfaceWord.orientableWord g) = 1 := by
  have : SurfaceWord.orientableWord g ∈
      (FreeGroup.lift fun p : Fin g × Fin 2 => ![m.a p.1, m.b p.1] p.2).ker :=
    m.generators.ker_eq ▸ Subgroup.subset_normalClosure rfl
  rw [m.lift_leftWord, MonoidHom.comp_apply, MonoidHom.mem_ker.1 this, map_one]

/-- The words of the second handlebody satisfy the relation of the surface. -/
theorem lift_rightWord_orientableWord (m : HeegaardMarking o g U V) :
    FreeGroup.lift m.rightWord (SurfaceWord.orientableWord g) = 1 := by
  have : SurfaceWord.orientableWord g ∈
      (FreeGroup.lift fun p : Fin g × Fin 2 => ![m.a p.1, m.b p.1] p.2).ker :=
    m.generators.ker_eq ▸ Subgroup.subset_normalClosure rfl
  rw [m.lift_rightWord, MonoidHom.comp_apply, MonoidHom.mem_ker.1 this, map_one]

/-- The words of the first handlebody generate its group. -/
theorem surjective_lift_leftWord (m : HeegaardMarking o g U V) :
    Function.Surjective (FreeGroup.lift m.leftWord) := by
  rw [m.lift_leftWord]
  exact (m.freeLeft.symm.surjective.comp (m.splitting.map_inclusion_surjective m.base)).comp
    m.generators.surjective

/-- The words of the second handlebody generate its group. -/
theorem surjective_lift_rightWord (m : HeegaardMarking o g U V) :
    Function.Surjective (FreeGroup.lift m.rightWord) := by
  rw [m.lift_rightWord]
  refine (m.freeRight.symm.surjective.comp ?_).comp m.generators.surjective
  intro z
  obtain ⟨w, hw⟩ := m.splitting.symm.map_inclusion_surjective
    ⟨(m.base : M), m.base.2.2, m.base.2.1⟩ z
  induction w using Path.Homotopic.Quotient.ind with | mk γ =>
  refine ⟨FundamentalGroup.fromPath (.mk (γ.map
    (continuous_inclusion (inter_comm V U).le))), ?_⟩
  rw [← hw]
  rfl

/-- Homomorphisms on the free groups of the two handlebodies that agree on the words of the
surface come from one on the group of the space. -/
theorem exists_hom (m : HeegaardMarking o g U V) {H : Type*} [Group H]
    (α β : FreeGroup (Fin g) →* H) (h : ∀ j, α (m.leftWord j) = β (m.rightWord j)) :
    ∃ ψ : FundamentalGroup M (m.base : M) →* H,
      (∀ z, ψ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) _
        (m.freeLeft z)) = α z) ∧
      ∀ z, ψ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, M)) _
        (m.freeRight z)) = β z := by
  obtain ⟨ψ, hl, hr⟩ := m.splitting.exists_hom m.base (α.comp m.freeLeft.symm.toMonoidHom)
    (β.comp m.freeRight.symm.toMonoidHom) fun z => by
    obtain ⟨w, rfl⟩ := m.generators.surjective z
    have e := DFunLike.congr_fun (FreeGroup.ext_hom (α.comp (FreeGroup.lift m.leftWord))
      (β.comp (FreeGroup.lift m.rightWord)) fun j => by simpa using h j) w
    rw [m.lift_leftWord, m.lift_rightWord] at e
    exact e
  exact ⟨ψ, fun z => (hl _).trans (by simp), fun z => (hr _).trans (by simp)⟩

/-- When first homology vanishes, the homology matrix is invertible over the integers. -/
theorem isUnit_det_homologyMatrix (m : HeegaardMarking o g U V)
    [Subsingleton (AbelianizedFundamentalGroup M (m.base : M))] :
    IsUnit (homologyMatrix m.leftWord m.rightWord).det := by
  set A := homologyMatrix m.leftWord m.rightWord with hA
  let K := LinearMap.range A.mulVecLin
  let e : Fin g × Fin 2 → Multiplicative ((Fin g × Fin 2 → ℤ) ⧸ K) := fun r =>
    Multiplicative.ofAdd (Submodule.Quotient.mk (Pi.single r 1))
  have row : ∀ k, k < 2 * g → ∃ r : Fin g × Fin 2, 2 * (r.1 : ℕ) + r.2 = k := fun k hk =>
    ⟨(⟨k / 2, by omega⟩, ⟨k % 2, by omega⟩), Nat.div_add_mod k 2⟩
  choose ru hru using fun k : Fin g => row k (by omega)
  choose rv hrv using fun k : Fin g => row (g + k) (by omega)
  let a := FreeGroup.lift fun k => e (ru k)
  let b := FreeGroup.lift fun k => (e (rv k))⁻¹
  have hsplit : ∀ r, (∃ k, r = ru k) ∨ ∃ k, r = rv k := fun r => by
    have inj : ∀ r' : Fin g × Fin 2, 2 * (r'.1 : ℕ) + r'.2 = 2 * (r.1 : ℕ) + r.2 → r = r' :=
      fun r' h' => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    by_cases h : 2 * (r.1 : ℕ) + r.2 < g
    · exact .inl ⟨⟨_, h⟩, inj _ (hru ⟨_, h⟩)⟩
    · exact .inr ⟨⟨2 * (r.1 : ℕ) + r.2 - g, by omega⟩,
        inj _ ((hrv _).trans (by simp; omega))⟩
  have hinj : Function.Injective (Sum.elim ru rv) := by
    rintro (k | k) (l | l) hkl <;>
    · have := congrArg (fun r : Fin g × Fin 2 => 2 * (r.1 : ℕ) + r.2) hkl
      simp only [Sum.elim_inl, Sum.elim_inr, hru, hrv] at this
      first
        | exact congrArg _ (Fin.ext (by omega))
        | omega
  let q : Fin g ⊕ Fin g ≃ Fin g × Fin 2 := Equiv.ofBijective (Sum.elim ru rv) ⟨hinj, fun r =>
    (hsplit r).elim (fun ⟨k, hk⟩ => ⟨.inl k, hk.symm⟩) fun ⟨k, hk⟩ => ⟨.inr k, hk.symm⟩⟩
  have hl : ∀ k c, A (ru k) c = exponentSum k (m.leftWord c) := fun k c => by
    have := hru k
    simp only [hA, homologyMatrix, Matrix.of_apply]
    rw [dif_pos (by omega)]
    exact congrArg (exponentSum · _) (Fin.ext this)
  have hr : ∀ k c, A (rv k) c = exponentSum k (m.rightWord c) := fun k c => by
    have := hrv k
    simp only [hA, homologyMatrix, Matrix.of_apply]
    rw [dif_neg (by omega)]
    exact congrArg (exponentSum · _) (Fin.ext (by simp; omega))
  -- the columns of the matrix are the relations of the cokernel
  have hab : ∀ c, a (m.leftWord c) = b (m.rightWord c) := by
    intro c
    have h0 : ∏ r, e r ^ A r c = 1 := by
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_prod, toAdd_one]
      simp only [toAdd_zpow, e, toAdd_ofAdd, ← Submodule.Quotient.mk_smul]
      simp only [← Submodule.mkQ_apply, ← map_sum]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨Pi.single c 1, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      funext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← q.prod_comp, Fintype.prod_sum_type] at h0
    rw [map_eq_prod_zpow_exponentSum a, map_eq_prod_zpow_exponentSum b]
    simp only [a, b, FreeGroup.lift_apply_of, inv_zpow, Finset.prod_inv_distrib]
    refine eq_inv_of_mul_eq_one_left (Eq.trans ?_ h0)
    show _ = (∏ k, e (ru k) ^ A (ru k) c) * ∏ k, e (rv k) ^ A (rv k) c
    simp only [hl, hr]
  obtain ⟨ψ, hψl, hψr⟩ := m.exists_hom a b hab
  have htriv : ∀ z, ψ z = 1 := fun z => by
    have : Subsingleton (Abelianization (FundamentalGroup M (m.base : M))) :=
      Additive.ofMul.injective.subsingleton
    rw [← Abelianization.lift_apply_of ψ z,
      Subsingleton.elim (Abelianization.of z) 1, map_one]
  have he : ∀ r, e r = 1 := fun r => by
    rcases hsplit r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simpa [a] using (hψl (FreeGroup.of k)).symm.trans (htriv _)
    · simpa [b] using (hψr (FreeGroup.of k)).symm.trans (htriv _)
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  refine LinearMap.range_eq_top.1 (show K = ⊤ from eq_top_iff.2 fun v _ => ?_)
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  have := (Submodule.Quotient.mk_eq_zero K).1 (congrArg Multiplicative.toAdd (he r))
  convert this using 1
  funext j
  simp [Pi.single_apply, eq_comm]

/-- In a simply connected space no irreducible representation of the surface extends to both
handlebodies. -/
theorem disjoint_handlebodyImage (m : HeegaardMarking o g U V) [SimplyConnectedSpace M] :
    Disjoint (handlebodyImage m.leftWord) (handlebodyImage m.rightWord) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, -, hv⟩
  obtain ⟨ψ, hl, -⟩ := m.exists_hom (FreeGroup.lift u) (FreeGroup.lift v)
    fun j => (congrFun hv j).symm
  have hone : ∀ w, FreeGroup.lift u w = 1 := fun w => by
    rw [← hl w, Subsingleton.elim (FundamentalGroup.map _ _ (m.freeLeft w)) 1, map_one]
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hpq⟩ := (isIrreducibleTuple_iff_range u).1 hu
  simp [hone] at hpq

/-- The words of a marked splitting of a homology sphere form a splitting pair. -/
theorem isSplittingPair {M : OrientedHomologySphere} {U V : Set M.carrier}
    (m : HeegaardMarking M.orientation g U V) : IsSplittingPair m.leftWord m.rightWord :=
  have := M.isIntegralHomologySphere.subsingleton_firstHomology (m.base : M.carrier)
  { relator_left := m.lift_leftWord_orientableWord
    relator_right := m.lift_rightWord_orientableWord
    surjective_left := m.surjective_lift_leftWord
    surjective_right := m.surjective_lift_rightWord
    isUnit_det := m.isUnit_det_homologyMatrix }

end HeegaardMarking

end Canon

end
