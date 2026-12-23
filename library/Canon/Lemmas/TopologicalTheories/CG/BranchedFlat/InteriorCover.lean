/-
The interior of the branched cover of a filling along a slice disc.
-/
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionManifold
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.HomologyBranching
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.InteriorData
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.Meridian

/-!
# The interior of a branched cover along a slice disc

The interior of the completion of a cyclic covering of the complement of a slice disc contains
the open disc as a closed flat plane, and the complement of the plane is the restricted covering,
which is connected since the interior carries the homology of the complement.

## Main results

* `FarTopology.CG.pow_eq_one_and_free_of_transitive`: the order of a transitive deck
  transformation.
* `FarTopology.CG.exists_interiorCover`: the plane and the covering of its complement.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology CassonGordon TopManifold
open SingularHomology

noncomputable section

namespace FarTopology.CG

/-- **The order of a transitive deck transformation.**  In a connected covering with `n` sheets a
deck transformation with transitive powers has order `n` and acts freely. -/
theorem pow_eq_one_and_free_of_transitive {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    [PreconnectedSpace E] [Nonempty E] {p : E → B} (hp : IsCoveringMap p) {T : E ≃ₜ E}
    (hT : ∀ a, p (T a) = p a) (htrans : ∀ a b, p a = p b → ∃ k : ℤ, (T ^ k) a = b) {n : ℕ}
    (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) :
    T ^ n = 1 ∧ (∀ a i, 0 < i → i < n → (T ^ i) a ≠ a) ∧
      ∀ a b, p a = p b → ∃ i : ℕ, b = (T ^ i) a := by
  have hfix : ∀ (k : ℤ) a, (T ^ k) a = a → T ^ k = 1 := fun k a ha =>
    Homeomorph.ext (congrFun (hp.eq_of_comp_eq (g₁ := ⇑(T ^ k)) (g₂ := id) (T ^ k).continuous
      continuous_id (funext fun b => apply_zpow_of_comp_eq hT k b) a ha))
  have hpow : ∀ (i : ℕ) b, p ((T ^ i) b) = p b := fun i b => by
    rw [← zpow_natCast]
    exact apply_zpow_of_comp_eq hT i b
  obtain ⟨a⟩ := ‹Nonempty E›
  have : Finite (p ⁻¹' {p a}) := (Nat.card_pos_iff.1 ((hcard (p a)).symm ▸ hn)).2
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite
    fun k : ℕ => (⟨(T ^ k) a, hpow k a⟩ : p ⁻¹' {p a})
  have hij' : (T ^ (i : ℤ)) a = (T ^ (j : ℤ)) a := by
    simpa using congrArg Subtype.val hij
  have hfin : IsOfFinOrder T := isOfFinOrder_iff_zpow_eq_one.2 ⟨(j : ℤ) - i, by omega,
    hfix _ ((T ^ (i : ℤ)) a) (by rw [← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel, hij'])⟩
  have hord : orderOf T = n := by
    refine (Nat.card_fin (orderOf T)).symm.trans ((Nat.card_eq_of_bijective
      (fun k : Fin (orderOf T) => (⟨(T ^ (k : ℕ)) a, hpow k a⟩ : p ⁻¹' {p a}))
      ⟨fun k l h => ?_, fun b => ?_⟩).trans (hcard (p a)))
    · have h' : (T ^ ((k : ℕ) : ℤ)) a = (T ^ ((l : ℕ) : ℤ)) a := by
        simpa using congrArg Subtype.val h
      have h1 := hfix (((k : ℕ) : ℤ) - (l : ℕ)) ((T ^ ((l : ℕ) : ℤ)) a)
        (by rw [← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel, h'])
      rw [zpow_sub, mul_inv_eq_one, zpow_natCast, zpow_natCast] at h1
      exact Fin.ext (pow_injOn_Iio_orderOf k.2 l.2 h1)
    · obtain ⟨k, hk⟩ := htrans a b b.2.symm
      refine ⟨⟨(k % (orderOf T : ℤ)).toNat, ?_⟩, Subtype.ext ?_⟩
      · have h0 : (0 : ℤ) < orderOf T := Int.natCast_pos.2 hfin.orderOf_pos
        have := Int.emod_lt_of_pos k h0
        have := Int.emod_nonneg k h0.ne'
        omega
      · show (T ^ (k % (orderOf T : ℤ)).toNat) a = b
        rw [← zpow_natCast, Int.toNat_of_nonneg
          (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hfin.orderOf_pos.ne')), zpow_mod_orderOf, hk]
  refine ⟨hord ▸ pow_orderOf_eq_one T, fun b i hi0 hin h => ?_, fun b c h => ?_⟩
  · have h1 := hfix i b (by rwa [zpow_natCast])
    rw [zpow_natCast] at h1
    exact pow_ne_one_of_lt_orderOf hi0.ne' (hord.symm ▸ hin) h1
  · obtain ⟨k, hk⟩ := htrans b c h
    refine ⟨(k % (orderOf T : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg
      (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hfin.orderOf_pos.ne')), zpow_mod_orderOf, hk]

variable {Q Y : Type} [TopologicalSpace Q] [CompactSpace Q] [MetricSpace Y] {D : Set Q} {B : Set Q}
  {e : C(Y, Q)}

/-- **The interior of the branched cover.**  It contains the open disc as a closed flat plane
whose complement is the restricted covering, and this is connected. -/
theorem exists_interiorCover (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D B) {E : Type} [TopologicalSpace E]
    [PathConnectedSpace E] {π : E → ↥Dᶜ} {τ : E ≃ₜ E} (hb : IsTotallyBranched π τ)
    (hπ : IsCoveringMap π) {n : ℕ} (hn : 0 < n) (hcard : ∀ y, Nat.card (π ⁻¹' {y}) = n) :
    ∃ (f : ℝ × ℝ → ↥(boundary 4 Q)ᶜ) (f' : ℝ × ℝ → ↥(boundary 4 (Completion π))ᶜ) (E₀ : Type)
      (_ : TopologicalSpace E₀) (_ : PathConnectedSpace E₀) (π₀ : C(E₀, ↥(range f)ᶜ))
      (G : E₀ ≃ₜ E₀) (h : E₀ ≃ₜ ↥(range f')ᶜ),
      IsClosedEmbedding f ∧ range f = Subtype.val ⁻¹' D ∧
      (∀ q, HasFlatChartAt 4 2 (range f) (f q)) ∧
      IsClosedEmbedding f' ∧ range f' = Subtype.val ⁻¹' (Completion.proj ⁻¹' D) ∧
      (∀ q, HasFlatChartAt 4 2 (range f') (f' q)) ∧
      IsCoveringMap π₀ ∧ Function.Surjective π₀ ∧ (∀ a, π₀ (G a) = π₀ a) ∧
      (∀ a b, π₀ a = π₀ b → ∃ i : ℕ, b = (G ^ i) a) ∧ G ^ n = 1 ∧
      (∀ a i, 0 < i → i < n → (G ^ i) a ≠ a) ∧
      ∀ a, Completion.proj (h a).1.1 = (π₀ a).1.1 := by
  have := hQ.t2Space
  have hS := hD.isProperSubmanifold
  have hV := hb.isTopologicalManifold hπ hn hcard hQ hS
  have := hV.t2Space
  have hopen : IsOpen (boundary 4 Q)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hQ.exists_halfSpace_chart).isOpen_compl
  have hopenV : IsOpen (boundary 4 (Completion π))ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hV.exists_halfSpace_chart).isOpen_compl
  have hbd := hb.mem_boundary_iff hπ hn hcard hQ hS
  obtain ⟨f, hf, hfr, hflat⟩ := exists_interiorPlane hD
  have hfD : ∀ q, ((f q : ↥(boundary 4 Q)ᶜ) : Q) ∈ D := fun q => hfr.subset (mem_range_self q)
  -- the plane upstairs
  let f' : ℝ × ℝ → ↥(boundary 4 (Completion π))ᶜ := fun q =>
    ⟨Completion.ofBranch ⟨(f q : Q), hfD q⟩, fun h => (f q).2 ((hbd _).1 h)⟩
  have hr' : range f' = Subtype.val ⁻¹' (Completion.proj ⁻¹' D) := by
    ext v
    constructor
    · rintro ⟨q, rfl⟩
      exact hfD q
    · intro hv
      obtain ⟨q, hq⟩ := hfr.superset
        (show (⟨Completion.proj v.1, fun h => v.2 ((hbd _).2 h)⟩ : ↥(boundary 4 Q)ᶜ) ∈
          Subtype.val ⁻¹' D from hv)
      refine ⟨q, Subtype.ext ?_⟩
      show Completion.ofBranch _ = v.1
      rw [Completion.eq_ofBranch_of_proj_mem (u := v.1) hv]
      exact congrArg Completion.ofBranch
        (Subtype.ext (congrArg (fun w : ↥(boundary 4 Q)ᶜ => (w : Q)) hq))
  have hf'c : Continuous f' := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q => ?_) _
    rw [ContinuousAt, Completion.nhds_ofBranch, Filter.tendsto_comap_iff]
    exact (continuous_subtype_val.comp hf.continuous).continuousAt
  have hf' : IsClosedEmbedding f' := by
    refine ⟨IsEmbedding.of_comp hf'c (g := fun v : ↥(boundary 4 (Completion π))ᶜ =>
      Completion.proj v.1) (Completion.continuous_proj.comp continuous_subtype_val)
      (show IsEmbedding fun q => ((f q : ↥(boundary 4 Q)ᶜ) : Q) from
        IsEmbedding.subtypeVal.comp hf.isEmbedding), ?_⟩
    rw [hr']
    exact (hS.2.1.preimage Completion.continuous_proj).preimage continuous_subtype_val
  have hflat' : ∀ q, HasFlatChartAt 4 2 (range f') (f' q) := fun q => by
    have hDflat : HasFlatChartAt 4 2 D (f q : Q) :=
      (hS.2.2 _ (hfD q)).resolve_right fun h => (f q).2 h.mem_boundary
    rw [hr']
    refine HasFlatChartAt.of_image_of_isOpenEmbedding hopenV.isOpenEmbedding_subtypeVal ?_
    refine (hb.hasFlatChartAt hπ hn hcard ⟨_, hfD q⟩ hDflat).of_inter_eq hopenV (f' q).2 ?_
    rw [Subtype.image_preimage_coe, inter_comm (boundary 4 (Completion π))ᶜ, inter_assoc,
      inter_self]
  -- the covering over the interior
  let U : Set ↥Dᶜ := {x | (x : Q) ∉ boundary 4 Q}
  let k : C(↥U, ↥(range f)ᶜ) :=
    ⟨fun x => ⟨⟨x.1.1, x.2⟩, fun h => x.1.2 (hfr.subset h)⟩, by fun_prop⟩
  let k' : C(↥(range f)ᶜ, ↥U) :=
    ⟨fun x => ⟨⟨x.1.1, fun h => x.2 (hfr.superset h)⟩, x.1.2⟩, by fun_prop⟩
  let ke : ↥U ≃ₜ ↥(range f)ᶜ :=
    { toFun := k, invFun := k', left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let π₀ : C(↥(π ⁻¹' U), ↥(range f)ᶜ) :=
    k.comp ⟨U.restrictPreimage π, hπ.continuous.restrictPreimage⟩
  let G : ↥(π ⁻¹' U) ≃ₜ ↥(π ⁻¹' U) :=
    τ.subtype fun a => show π a ∈ U ↔ π (τ a) ∈ U by rw [hb.1]
  have hGpow : ∀ (i : ℕ) a, (((G ^ i) a : ↥(π ⁻¹' U)) : E) = (τ ^ i) a.1 := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro a
      rw [pow_succ, pow_succ, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
      rfl
  have hcov : IsCoveringMap π₀ := (hπ.restrictPreimage U).homeomorph_comp ke
  have hsurj : Function.Surjective π := fun y => by
    obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.1 ((hcard y).symm ▸ hn)).1
    exact ⟨a, ha⟩
  obtain ⟨hord, hfree, hnat⟩ := pow_eq_one_and_free_of_transitive hπ hb.1 hb.2.1 hn hcard
  -- connected
  obtain ⟨hh, hhe⟩ := exists_homotopyEquiv_interior_compl hQ he heb hS.2.1
  have : PathConnectedSpace ↥Dᶜ := hsurj.pathConnectedSpace hπ.continuous
  let c : ↥((Subtype.val ⁻¹' D : Set ↥(boundary 4 Q)ᶜ)ᶜ) → ↥U := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  have hc : Continuous c := by fun_prop
  have : PathConnectedSpace ↥((Subtype.val ⁻¹' D : Set ↥(boundary 4 Q)ᶜ)ᶜ) :=
    hh.pathConnectedSpace
  have : PathConnectedSpace ↥U :=
    Function.Surjective.pathConnectedSpace (f := c) (fun x => ⟨⟨⟨x.1.1, x.2⟩, x.1.2⟩, rfl⟩) hc
  have hj : Function.Surjective (integralH1.map (interiorComplIncl 4 D)) := by
    rw [← hhe]
    exact integralH1.surjective_map_of_comp_homotopic_id hh.right_inv
  obtain ⟨a₀, ha₀⟩ := exists_joinedIn_of_surjective_homology hπ hsurj hb.1 hb.2.1
    (interiorComplIncl 4 D) ((surjective_integralH1_map_iff _).1 hj)
  have hrU : range (interiorComplIncl 4 D) ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact x.1.2
  have hconn : PathConnectedSpace ↥(π ⁻¹' U) := isPathConnected_iff_pathConnectedSpace.1
    (hb.isPathConnected_preimage hπ (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
      (ha₀.mono (preimage_mono hrU)))
  -- the complement of the plane
  let j : C(↥(π ⁻¹' U), ↥(boundary 4 (Completion π))ᶜ) :=
    ⟨fun a => ⟨Completion.ofCover a.1, fun h => a.2 ((hbd _).1 h)⟩,
      ((Completion.isOpenEmbedding_ofCover hπ.continuous).continuous.comp
        continuous_subtype_val).subtype_mk _⟩
  have hj' : IsEmbedding j := IsEmbedding.of_comp j.continuous continuous_subtype_val
    ((Completion.isOpenEmbedding_ofCover hπ.continuous).isEmbedding.comp IsEmbedding.subtypeVal)
  have hjr : range j = (range f')ᶜ := by
    rw [hr']
    ext v
    constructor
    · rintro ⟨a, rfl⟩ h
      exact (π a.1).2 h
    · intro hv
      obtain ⟨a, ha⟩ := Completion.exists_ofCover_of_proj_notMem (u := v.1) hv
      exact ⟨⟨a, fun h => v.2 (ha ▸ (hbd (Completion.ofCover a)).2 h)⟩, Subtype.ext ha⟩
  refine ⟨f, f', _, inferInstance, hconn, π₀, G, hj'.toHomeomorph.trans (Homeomorph.setCongr hjr),
    hf, hfr, hflat hopen, hf', hr', hflat', hcov, fun y => ?_, fun a => ?_, fun a b h => ?_, ?_,
    fun a i hi hin h => hfree a.1 i hi hin (by rw [← hGpow, h]), fun a => rfl⟩
  · obtain ⟨a, ha⟩ := hsurj (k' y).1
    exact ⟨⟨a, by rw [mem_preimage, ha]; exact (k' y).2⟩, Subtype.ext (Subtype.ext
      (congrArg (fun x : ↥Dᶜ => (x : Q)) ha))⟩
  · exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥Dᶜ => (x : Q)) (hb.1 a.1)))
  · obtain ⟨i, hi⟩ := hnat a.1 b.1 (Subtype.ext (congrArg (fun x : ↥(range f)ᶜ => x.1.1) h))
    exact ⟨i, Subtype.ext (hi.trans (hGpow i a).symm)⟩
  · exact Homeomorph.ext fun a => Subtype.ext (by rw [hGpow, hord]; rfl)

end FarTopology.CG
