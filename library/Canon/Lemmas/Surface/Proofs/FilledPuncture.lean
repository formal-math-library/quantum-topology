/-
A puncture of a smooth surface with boundary filled in.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.PunctureDiffeomorph
import Canon.Lemmas.Surface.PeripheralAroundChart
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Complement
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Step

/-!
# Filling in a puncture

A smooth oriented surface with punctures and boundary circles is a smooth oriented surface with one
puncture less, without an inner point.

Route: a punctured disc round the puncture is diffeomorphic to a sphere without two points, and the
disc that the sphere has at the end is glued in.

## Main result

* `Surface.IsOfType.exists_filled_puncture`.
-/

open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

noncomputable section

namespace Surface

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- **A puncture filled in.** -/
theorem IsOfType.exists_filled_puncture {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g b n : ℕ} (hS : IsOfType S g b (n + 1)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 2) Y)
      (_ : IsManifold (𝓡∂ 2) ∞ Y) (oY : Manifold.Orientation (𝓡∂ 2) Y) (j : S → Y) (p : Y),
      IsOfType Y g b n ∧ Injective j ∧ range j = {p}ᶜ ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧
        o.Preserves oY j ∧ (𝓡∂ 2).IsInteriorPoint p := by
  classical
  obtain ⟨D, Q, hD, hdisj, hDQ, hcard, ⟨e⟩⟩ := hS
  obtain ⟨q, hq⟩ : Q.Nonempty := Finset.card_pos.1 (by omega)
  -- the topological surface
  set A : Set (standard g) := (⋃ j, D j '' ball 0 1) ∪ (Q.erase q : Finset (standard g)) with hA
  have hqD : ∀ j, q ∉ D j '' closedBall 0 1 := fun j h => disjoint_left.1 (hDQ j) h hq
  have hqA : q ∈ Aᶜ := by
    rintro (h | h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hqD j (image_mono ball_subset_closedBall hj)
    · simp at h
  let p : ↥Aᶜ := ⟨q, hqA⟩
  have hT : IsOfType ↥Aᶜ g b n := ⟨D, Q.erase q, hD, hdisj,
    fun j => (hDQ j).mono_right (Finset.coe_subset.2 (Finset.erase_subset q Q)),
    by rw [Finset.card_erase_of_mem hq, hcard, Nat.add_sub_cancel], ⟨.refl _⟩⟩
  have hsub : ((⋃ j, D j '' ball 0 1) ∪ (Q : Set (standard g)))ᶜ ⊆ Aᶜ :=
    compl_subset_compl.2
      (union_subset_union_right _ (Finset.coe_subset.2 (Finset.erase_subset q Q)))
  let i : S → ↥Aᶜ := inclusion hsub ∘ e
  have hir : range i = {p}ᶜ := by
    rw [e.surjective.range_comp, range_inclusion]
    ext ⟨x, hxA⟩
    have h1 : x ∉ ⋃ j, D j '' ball 0 1 := fun h => hxA (.inl h)
    have h2 : x ∈ Q → x = q := fun h => by_contra fun hne =>
      hxA (.inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, h⟩)))
    rw [mem_compl_singleton_iff, ← Subtype.coe_ne_coe]
    refine ⟨fun h hxq => h (.inr (Finset.mem_coe.2 ?_)), fun h hx => hx.elim h1 fun hx => h (h2 hx)⟩
    exact (show x = q from hxq) ▸ hq
  have hi : IsOpenEmbedding i :=
    ⟨(IsEmbedding.inclusion hsub).comp e.isEmbedding, hir ▸ isOpen_compl_singleton⟩
  have hip : ∀ x, i x ≠ p := fun x => hir.le (mem_range_self x)
  -- a disc round the puncture
  let O : Opens (standard g) := ⟨((⋃ j, D j '' closedBall 0 1) ∪ (Q.erase q : Finset _))ᶜ,
    ((isClosed_iUnion_of_finite fun j => ((isCompact_closedBall _ _).image
      (hD j).continuous).isClosed).union (Finset.finite_toSet _).isClosed).isOpen_compl⟩
  have hO : (O : Set (standard g)) ⊆ Aᶜ := compl_subset_compl.2
    (union_subset_union_left _ (iUnion_mono fun j => image_mono ball_subset_closedBall))
  obtain ⟨κ', hκ', hκ'0⟩ := exists_isOpenEmbedding_plane O ⟨q, by
    rintro (h | h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hqD j hj
    · simp at h⟩
  let κ : E2 → ↥Aᶜ := inclusion hO ∘ κ'
  have hκ : IsOpenEmbedding κ := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_inclusion hO) (inclusion_injective hO) (O.isOpen.isOpenMap_inclusion hO)).comp hκ'
  have hκ0 : κ 0 = p := Subtype.ext
    (show ((κ' 0 : O) : standard g) = q from congrArg Subtype.val hκ'0)
  have hex : ∀ v : ({0}ᶜ : Set E2), ∃ x, i x = κ v := fun v => hir.ge fun h =>
    v.2 (hκ.injective ((mem_singleton_iff.1 h).trans hκ0.symm))
  choose a ha using hex
  have hae : IsOpenEmbedding a := by
    refine IsOpenEmbedding.of_comp a hi ?_
    rw [show i ∘ a = κ ∘ Subtype.val from funext ha]
    exact hκ.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  let U : Opens S := ⟨range a, hae.isOpen_range⟩
  have hU : IsOfType U 0 0 2 :=
    (isOfType_plane.compl_singleton_of_finite_compl 0).of_homeomorph hae.isEmbedding.toHomeomorph
  let a' : ({0}ᶜ : Set E2) ≃ₜ U := hae.isEmbedding.toHomeomorph
  -- a sphere without two points
  obtain ⟨F, _, _, _, oF, Φ₀, hF, -⟩ := Skein.exists_halfSpace_model (standardOrientation 0)
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard 0)))
  have := hF.t2Space
  have := hF.compactSpace
  obtain ⟨s₁, s₂, hs⟩ : ∃ s₁ s₂ : F, s₁ ≠ s₂ :=
    ⟨Φ₀ ⟨_, point₃_mem_standard_zero (a := 0) (b := 0) (c := 1) (by norm_num)⟩,
      Φ₀ ⟨_, point₃_mem_standard_zero (a := 0) (b := 0) (c := -1) (by norm_num)⟩, fun h => by
        have := congrFun (congrArg (fun y : standard 0 => (y : EuclideanSpace ℝ (Fin 3)).ofLp)
          (Φ₀.injective h)) 2
        simp [point₃] at this
        norm_num at this⟩
  let V : Opens F := ⟨{s₁, s₂}ᶜ, (toFinite {s₁, s₂}).isClosed.isOpen_compl⟩
  have hVc : (V : Set F)ᶜ = {s₁, s₂} := compl_compl _
  have hV : IsOfType V 0 0 2 := by
    have h := hF.of_finite_compl V (hVc ▸ toFinite _)
    rwa [hVc, ncard_pair hs] at h
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isOfType_punctured (o.restrictOpens U)
    (oF.restrictOpens V) hU hV
  -- the end of the sphere at the puncture
  let f : E2 → F := fun v => if h : v ∈ ({0}ᶜ : Set E2) then (Φ (a' ⟨v, h⟩) : F) else s₁
  let k : F → E2 := fun y => if h : y ∈ V then (a'.symm (Φ.symm ⟨y, h⟩) : E2) else 0
  have hf : ∀ v : ({0}ᶜ : Set E2), f v = Φ (a' v) := fun v => dif_pos v.2
  have hk : ∀ y : V, k y = a'.symm (Φ.symm y) := fun y => dif_pos y.2
  obtain ⟨ψ, hψ, hψf, hψ0⟩ := exists_continuous_extension (P := {0}) (Q := {s₁, s₂})
    (finite_singleton (0 : E2)) (Manifold.hasConnectedPunctures _) (toFinite _) (f := f) (g := k)
    (continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
      (Φ.continuous.comp a'.continuous)).congr fun v => (hf v).symm))
    (continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
      (a'.symm.continuous.comp Φ.symm.continuous)).congr fun y : V => (hk y).symm))
    (fun y hy => (hk ⟨y, hy⟩).symm ▸ (a'.symm (Φ.symm ⟨y, hy⟩)).2) fun v hv => by
      rw [hf ⟨v, hv⟩, hk, Φ.symm_apply_apply, a'.symm_apply_apply]
  have hψv : ∀ v : ({0}ᶜ : Set E2), ψ v = Φ (a' v) := fun v => (hψf v.2).trans (hf v)
  have hψV : ψ 0 ∉ V := fun h => h (hψ0 rfl)
  have hψV' : ∀ v, v ≠ 0 → ψ v ∈ V := fun v hv => hψv ⟨v, hv⟩ ▸ (Φ (a' ⟨v, hv⟩)).2
  have hψi : Injective ψ := fun v w h => by
    by_cases hv : v = 0 <;> by_cases hw : w = 0
    · rw [hv, hw]
    · exact absurd (h ▸ hψV' w hw) (hv ▸ hψV)
    · exact absurd (h ▸ hψV' v hv) (hw ▸ hψV)
    · rw [hψv ⟨v, hv⟩, hψv ⟨w, hw⟩] at h
      exact congrArg Subtype.val (a'.injective (Φ.injective (Subtype.ext h)))
  have hψe : IsOpenEmbedding ψ := by
    let L : ℂ ≃ₜ E2 := Complex.orthonormalBasisOneI.repr.toHomeomorph
    have h := (isOpenEmbedding_of_injective_of_isPlanarAt hF.isPlanarAt (hψ.comp L.continuous)
      (hψi.comp L.injective)).comp L.symm.isOpenEmbedding
    rwa [show (ψ ∘ L) ∘ L.symm = ψ from funext fun v => congrArg ψ (L.apply_symm_apply v)] at h
  -- the disc of the sphere is glued in
  let N : Opens F := ⟨range ψ, hψe.isOpen_range⟩
  have hVN : ∀ x : U, (Φ x : F) ∈ N := fun x => ⟨a'.symm x, by rw [hψv, a'.apply_symm_apply]⟩
  let σ : S → N := fun x => if h : x ∈ U then ⟨Φ ⟨x, h⟩, hVN _⟩ else ⟨ψ 0, mem_range_self 0⟩
  have hσ : ∀ x : U, σ x = ⟨Φ x, hVN x⟩ := fun x => dif_pos x.2
  have hσi : InjOn σ U := fun x hx y hy h => by
    rw [hσ ⟨x, hx⟩, hσ ⟨y, hy⟩] at h
    exact congrArg Subtype.val (Φ.injective (Subtype.ext (congrArg (fun z : N => (z : F)) h)))
  have hσd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ σ x := fun x hx => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_right
      (Manifold.isLocalDiffeomorph_subtype_val U ⟨x, hx⟩) ?_
    rw [show σ ∘ Subtype.val = fun y : U => (⟨Φ y, hVN y⟩ : N) from funext hσ]
    exact Manifold.isLocalDiffeomorph_codRestrict_opens (f := fun y : U => (Φ y : F))
      (fun y => IsLocalDiffeomorphAt.comp (𝓡∂ 2) F (Φ.isLocalDiffeomorph y)
        (Manifold.isLocalDiffeomorph_subtype_val V _)) N hVN ⟨x, hx⟩
  have : Nonempty S := (exists_ne (0 : E2)).elim fun v hv => ⟨a ⟨v, hv⟩⟩
  obtain ⟨G, hGU, hGV, hGσ, hGs⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U σ hσi hσd
  have := Manifold.OpenGluing.isManifold hGs
  have hσo : ∀ x ∈ G.U, o.PreservesAt (oF.restrictOpens N) G.σ x := by
    rw [hGU, hGσ]
    intro x hx
    have hd := (hσd x hx).contMDiffAt.mdifferentiableAt (by simp)
    have hsd : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
        (W : Opens M) (w : W), MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : W → M) w :=
      fun W w => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    refine Manifold.Orientation.PreservesAt.of_comp_right (o.restrictOpens_preserves U ⟨x, hx⟩) ?_
      hd (hsd U _)
    refine Manifold.Orientation.PreservesAt.of_comp_left (oF.restrictOpens_preserves N _) ?_
      (hsd N _) (MDifferentiableAt.comp _ hd (hsd U ⟨x, hx⟩))
    rw [show (Subtype.val : N → F) ∘ σ ∘ Subtype.val = Subtype.val ∘ Φ from
      funext fun y => congrArg Subtype.val (hσ y)]
    exact (oF.restrictOpens_preserves V _).comp (hΦ ⟨x, hx⟩) (hsd V _)
      (Φ.mdifferentiable (by simp) _)
  obtain ⟨oG, hoG, -⟩ := Manifold.OpenGluing.exists_orientation
    (⟨fun x hx => (hGs.1 x hx).of_le (by simp), fun y hy => (hGs.2 y hy).of_le (by simp)⟩) o
    (oF.restrictOpens N) hσo
  let c : N := ⟨ψ 0, mem_range_self 0⟩
  have hc : ∀ x ∈ U, σ x ≠ c := fun x hx h => hψV (by
    rw [show ψ 0 = Φ ⟨x, hx⟩ from (congrArg Subtype.val (h.symm.trans (hσ ⟨x, hx⟩)))]
    exact (Φ _).2)
  let u : E2 ≃ₜ N := hψe.isEmbedding.toHomeomorph
  have hua : ∀ v : ({0}ᶜ : Set E2), σ (a v) = u v := fun v =>
    (hσ (a' v)).trans (Subtype.ext (hψv v).symm)
  refine ⟨G.Space, inferInstance, inferInstance, this, oG, G.inl, G.inr c,
    ?_, G.inl_injective, ?_, Manifold.OpenGluing.isLocalDiffeomorphAt_inl hGs, hoG, ?_⟩
  · -- the glued space is the topological surface
    have hiu : ∀ x y, i x = κ (u.symm y) ↔ x ∈ G.U ∧ G.σ x = y := fun x y => by
      rw [hGU, hGσ]
      constructor
      · intro h
        have hv : u.symm y ∈ ({0}ᶜ : Set E2) := fun h0 =>
          hip x (h.trans ((congrArg κ (mem_singleton_iff.1 h0)).trans hκ0))
        obtain rfl := hi.injective (h.trans (ha ⟨_, hv⟩).symm)
        exact ⟨mem_range_self _, (hua _).trans (u.apply_symm_apply y)⟩
      · rintro ⟨⟨v, rfl⟩, rfl⟩
        rw [hua, u.symm_apply_apply, ha]
    let T : C(S ⊕ N, ↥Aᶜ) := ⟨Sum.elim i (κ ∘ u.symm),
      hi.continuous.sumElim (hκ.continuous.comp u.symm.continuous)⟩
    have hT' : IsQuotientMap T := (hi.isOpenMap.sumElim
      (hκ.isOpenMap.comp u.symm.isOpenMap)).isQuotientMap T.continuous fun x => by
        by_cases hx : x = p
        · exact ⟨.inr c, (congrArg κ (u.symm_apply_apply 0)).trans (hκ0.trans hx.symm)⟩
        · obtain ⟨y, rfl⟩ := hir.ge (mem_compl_singleton_iff.2 hx)
          exact ⟨.inl y, rfl⟩
    let R : C(S ⊕ N, G.Space) := ⟨G.proj, G.continuous_proj⟩
    have hR : IsQuotientMap R :=
      G.isLocalHomeomorph_proj.isOpenMap.isQuotientMap G.continuous_proj G.surjective_proj
    have hker : Setoid.ker T = Setoid.ker R := Setoid.ext fun w w' => by
      rcases w with x | y <;> rcases w' with x' | y'
      · exact hi.injective.eq_iff.trans G.inl_injective.eq_iff.symm
      · exact (hiu x y').trans G.inl_eq_inr_iff.symm
      · exact eq_comm.trans ((hiu x' y).trans (G.inl_eq_inr_iff.symm.trans eq_comm))
      · exact (hκ.injective.comp u.symm.injective).eq_iff.trans G.inr_injective.eq_iff.symm
    exact hT.of_homeomorph (hT'.homeomorph.symm.trans (hker ▸ hR.homeomorph))
  · ext w
    constructor
    · rintro ⟨x, rfl⟩ h
      obtain ⟨hx, h⟩ := G.inl_eq_inr_iff.1 (mem_singleton_iff.1 h)
      rw [hGU] at hx
      rw [hGσ] at h
      exact hc x hx h
    · intro hw
      obtain ⟨x | y, rfl⟩ := G.surjective_proj w
      · exact mem_range_self x
      · have hv : u.symm y ∈ ({0}ᶜ : Set E2) := fun h0 =>
          hw (congrArg G.inr (u.symm_apply_eq.1 (mem_singleton_iff.1 h0)))
        refine ⟨a ⟨_, hv⟩, G.inl_eq_inr_iff.2 ⟨?_, ?_⟩⟩
        · rw [hGU]
          exact mem_range_self _
        · rw [hGσ]
          exact (hua _).trans (u.apply_symm_apply y)
  · exact ((Manifold.OpenGluing.isLocalDiffeomorphAt_inr hGs c).isInteriorPoint_iff (by simp)).1
      (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hF.isInteriorPoint _ _))

end Surface
