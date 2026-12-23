/-
Diffeomorphisms which are the ends of compactly supported isotopies.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Pushes of an oriented manifold

`Manifold.IsPush o U Φ` says that the diffeomorphism `Φ` of the oriented manifold `(M, o)` is the
end of a smooth isotopy, starting at the identity, of orientation-preserving diffeomorphisms all
of which fix the points outside one compact subset of `U`.  Pushes compose and can be inverted,
pushes with disjoint supports are put together, and a supported family of a vector space gives a
push along a parametrisation of an open set.

## Main results

* `Manifold.IsSupportedFamily.exists_isPush`: the implant of a supported family.
* `Manifold.exists_isPush_pieces`: pushes with disjoint supports.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The diffeomorphism `Φ` is the end of a compactly supported smooth isotopy in `U` of
orientation-preserving diffeomorphisms which starts at the identity. -/
def IsPush (o : Manifold.Orientation I M) (U : Set M) (Φ : M ≃ₘ⟮I, I⟯ M) : Prop :=
  ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (ψ p.1).symm p.2) ∧
    (∀ t, o.Preserves o (ψ t)) ∧ (∀ y, ψ 0 y = y) ∧ (∀ y, ψ 1 y = Φ y) ∧
    ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ t, ∀ y ∉ C, ψ t y = y

namespace IsPush

variable {U U' : Set M} {Φ Φ' : M ≃ₘ⟮I, I⟯ M}

/-- The identity is a push. -/
theorem refl (U : Set M) : IsPush o U (Diffeomorph.refl I M ∞) :=
  ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, contMDiff_snd,
    fun _ x => Orientation.preservesAt_id o x, fun _ => rfl, fun _ => rfl, ∅, isCompact_empty,
    empty_subset _, fun _ _ _ => rfl⟩

/-- A push in a set is a push in every larger set. -/
theorem mono (h : IsPush o U Φ) (hU : U ⊆ U') : IsPush o U' Φ := by
  obtain ⟨ψ, h1, h2, h3, h4, h5, C, hC, hCU, hid⟩ := h
  exact ⟨ψ, h1, h2, h3, h4, h5, C, hC, hCU.trans hU, hid⟩

/-- A push preserves orientation. -/
theorem preserves (h : IsPush o U Φ) : o.Preserves o Φ := by
  obtain ⟨ψ, -, -, h3, -, h5, -⟩ := h
  have e : (ψ 1 : M → M) = Φ := funext h5
  exact e ▸ h3 1

/-- A push fixes the points outside its set. -/
theorem eq_of_notMem (h : IsPush o U Φ) {y : M} (hy : y ∉ U) : Φ y = y := by
  obtain ⟨ψ, -, -, -, -, h5, C, -, hCU, hid⟩ := h
  rw [← h5]
  exact hid 1 y fun hC => hy (hCU hC)

/-- A push carries its set onto itself. -/
theorem mem_iff (h : IsPush o U Φ) (y : M) : Φ y ∈ U ↔ y ∈ U := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_contra hne
    exact hne (h.eq_of_notMem hne ▸ hy)
  · by_contra hne
    have e : Φ y = y := Φ.injective (h.eq_of_notMem hne)
    exact hne (by rwa [e])

/-- Pushes compose. -/
theorem trans (h : IsPush o U Φ) (h' : IsPush o U Φ') : IsPush o U (Φ.trans Φ') := by
  obtain ⟨ψ, a1, a2, a3, a4, a5, C, hC, hCU, hid⟩ := h
  obtain ⟨ψ', b1, b2, b3, b4, b5, C', hC', hC'U, hid'⟩ := h'
  refine ⟨fun t => (ψ t).trans (ψ' t), b1.comp (contMDiff_fst.prodMk a1),
    a2.comp (contMDiff_fst.prodMk b2), fun t x => ?_, fun y => ?_, fun y => ?_, C ∪ C',
    hC.union hC', union_subset hCU hC'U, fun t y hy => ?_⟩
  · exact (b3 t (ψ t x)).comp (a3 t x) ((ψ' t).contMDiff.mdifferentiableAt (by simp))
      ((ψ t).contMDiff.mdifferentiableAt (by simp))
  · simp [a4, b4]
  · simp [a5, b5]
  · simp [hid t y fun h => hy (Or.inl h), hid' t y fun h => hy (Or.inr h)]

/-- The inverse of a push is a push. -/
theorem symm (h : IsPush o U Φ) : IsPush o U Φ.symm := by
  obtain ⟨ψ, a1, a2, a3, a4, a5, C, hC, hCU, hid⟩ := h
  refine ⟨fun t => (ψ t).symm, a2, a1, fun t y => ?_, fun y => ?_, fun y => ?_, C, hC, hCU,
    fun t y hy => ?_⟩
  · have hid' : (ψ t : M → M) ∘ (ψ t).symm = id := funext (ψ t).apply_symm_apply
    refine (a3 t ((ψ t).symm y)).of_comp_left ?_
      ((ψ t).contMDiff.mdifferentiableAt (by simp))
      ((ψ t).symm.contMDiff.mdifferentiableAt (by simp))
    rw [hid']
    exact Orientation.preservesAt_id o y
  · refine (ψ 0).injective ?_
    change ψ 0 ((ψ 0).symm y) = ψ 0 y
    rw [Diffeomorph.apply_symm_apply, a4]
  · refine (ψ 1).injective ?_
    change ψ 1 ((ψ 1).symm y) = ψ 1 (Φ.symm y)
    rw [Diffeomorph.apply_symm_apply, a5, Diffeomorph.apply_symm_apply]
  · refine (ψ t).injective ?_
    change ψ t ((ψ t).symm y) = ψ t y
    rw [Diffeomorph.apply_symm_apply, hid t y hy]

end IsPush

/-- **Pushes with disjoint supports** `S i` are put together to one push which is `Φ i` on `S i`
and the identity outside all of them. -/
theorem exists_isPush_pieces {ι : Type*} [Finite ι] {Φ : ι → M ≃ₘ⟮I, I⟯ M} {S : ι → Set M}
    (hΦ : ∀ i, IsPush o (S i) (Φ i)) (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, IsPush o (⋃ i, S i) Ψ ∧ (∀ i, ∀ y ∈ S i, Ψ y = Φ i y) ∧
      ∀ y, (∀ i, y ∉ S i) → Ψ y = y := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ Ψ : M ≃ₘ⟮I, I⟯ M, IsPush o (⋃ i, S i) Ψ ∧
      (∀ i ∈ s, ∀ y ∈ S i, Ψ y = Φ i y) ∧ ∀ y, (∀ i ∈ s, y ∉ S i) → Ψ y = y by
    obtain ⟨Ψ, h1, h2, h3⟩ := this Finset.univ
    exact ⟨Ψ, h1, fun i => h2 i (Finset.mem_univ i), fun y hy => h3 y fun i _ => hy i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl I M ∞, IsPush.refl _, by simp, fun y _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨Ψ, h1, h2, h3⟩ := ih
    refine ⟨Ψ.trans (Φ a), h1.trans ((hΦ a).mono (subset_iUnion S a)), fun i hi y hy => ?_,
      fun y hy => ?_⟩
    · rw [Diffeomorph.coe_trans, comp_apply]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h3 y fun j hj hyj => disjoint_left.1 (hS (show i ≠ j from
          fun e => ha (e ▸ hj))) hy hyj]
      · rw [h2 i hi y hy]
        exact (hΦ a).eq_of_notMem fun h => disjoint_left.1 (hS (show i ≠ a from
          fun e => ha (e ▸ hi))) (((hΦ i).mem_iff y).2 hy) h
    · rw [Diffeomorph.coe_trans, comp_apply, h3 y fun i hi => hy i (Finset.mem_insert_of_mem hi),
        (hΦ a).eq_of_notMem (hy a (Finset.mem_insert_self a s))]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ F] [T2Space M] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The implant of a supported family.**  Let `q` parametrise an open subset of the oriented
manifold `M` by the open set `W` of `E`, preserving orientation, and let `Θ` be a family
supported in `W`.  Then the map which reads `Θ 1` through `q` on `q '' W` and is the identity
elsewhere is a push in `q '' W`. -/
theorem IsSupportedFamily.exists_isPush {Θ : ℝ → E → E}
    (oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))) {q : E → M} {W : Set E} (hW : IsOpen W)
    (hsm : ContMDiffOn 𝓘(ℝ, E) I ∞ q W)
    (hor : ∀ z ∈ W, (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o q z) (hinj : InjOn q W)
    (h : IsSupportedFamily W Θ) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, IsPush o (q '' W) Φ ∧ ∀ z ∈ W, Φ (q z) = q (Θ 1 z) := by
  obtain ⟨-, -, -, C, hC, hCW, hid⟩ := id h
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  obtain ⟨-, -, -, C', hC', hC'W, hid'⟩ := id hΘ'
  have hbij : ∀ z ∈ W, Bijective (mfderiv 𝓘(ℝ, E) I q z) := fun z hz => by
    obtain ⟨A, hA, -⟩ := hor z hz
    have : (mfderiv 𝓘(ℝ, E) I q z : _ → _) = A := funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  have hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z := fun z hz => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ (hbij z hz)
    filter_upwards [hW.mem_nhds hz] with y hy using hsm.contMDiffAt (hW.mem_nhds hy)
  have hs1 := contMDiff_implantOn (V := ℝ) hW hq hinj hC hCW h.1 hid fun t z hz => h.mapsTo t hz
  have hs2 := contMDiff_implantOn (V := ℝ) hW hq hinj hC' hC'W hΘ'.1 hid'
    fun t z hz => hΘ'.mapsTo t hz
  have hinv' : ∀ {A B : ℝ → E → E} (t : ℝ), IsSupportedFamily W B → (∀ z, A t (B t z) = z) →
      ∀ y, implantOn q W (A t) (implantOn q W (B t) y) = y := by
    intro A B t hB hAB y
    by_cases hy : y ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (hB.mapsTo t hz), hAB]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  let ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t =>
    { toEquiv :=
        { toFun := implantOn q W (Θ t)
          invFun := implantOn q W (Θ' t)
          left_inv := hinv' t h fun z => (hinv t z).1
          right_inv := hinv' t hΘ' fun z => (hinv t z).2 }
      contMDiff_toFun := hs1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := hs2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  have hψ : ∀ t, ∀ z ∈ W, ψ t (q z) = q (Θ t z) := fun t z hz => implantOn_apply hinj _ hz
  have hoff : ∀ t, ∀ y ∉ q '' C, ψ t y = y := fun t y hy =>
    implantOn_of_notMem_image hinj (hid t) hy
  refine ⟨ψ 1, ⟨ψ, hs1, hs2, fun t y => ?_, fun y => ?_, fun y => rfl, q '' C,
    hC.image_of_continuousOn (hsm.continuousOn.mono hCW), image_mono hCW, hoff⟩, hψ 1⟩
  · by_cases hy : y ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hy
      have hW' := h.mapsTo t hz
      have h1 : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o (q ∘ Θ t) z :=
        (hor _ hW').comp (Orientation.preservesAt_ofModel_of_det_pos oE (h.det_fderiv_pos t z))
          ((hsm.contMDiffAt (hW.mem_nhds hW')).mdifferentiableAt (by simp))
          ((h.contDiff t).contMDiff.mdifferentiableAt (by simp))
      have h2 : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o (ψ t ∘ q) z := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hW.mem_nhds hz] with w hw
        exact (hψ t w hw).symm
      exact (hor z hz).of_comp_right h2 ((ψ t).contMDiff.mdifferentiableAt (by simp))
        ((hsm.contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp))
    · refine (Orientation.preservesAt_id o y).congr_of_eventuallyEq ?_
      have hcl : IsClosed (q '' C) := isClosed_image_of_isLocalDiffeomorphAt hq hC hCW
      filter_upwards [hcl.isOpen_compl.mem_nhds fun hyC => hy (image_mono hCW hyC)] with w hw
      exact (hoff t w hw).symm
  · exact implantOn_of_notMem_image (C := ∅) hinj (fun z _ => h.2.1 z) (by simp)

end Manifold
