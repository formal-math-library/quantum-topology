/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.TopologicalFour.InfiniteCyclic.RadialChart
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The group of the complement of a pushed surface

Remove from the four-ball, in radial coordinates, a surface `F` at radius `1/2`, and the radii at
least `1/2` over its boundary `C` and over a set `Z`, but keep the radius `1/2` over an open
subset `W` of `Z`.  If what is left of `F` off `C ∪ Z` is path connected and has a two-sided
collar, the fundamental group is infinite cyclic: cut along the radii greater than `1/2` over `F`
the space is star-shaped about the centre, and the collar is crossed by one loop.

## Main definitions and results

* `TopologicalFour.InfiniteCyclic.cutComplement`: the space.
* `TopologicalFour.InfiniteCyclic.fundamentalGroup_cutComplement`: it is path connected and its
  group is infinite cyclic.
-/

open Set Metric Knot Topology

noncomputable section

namespace TopologicalFour.InfiniteCyclic

variable {J : Set ℝ} {F C Z W : Set (EuclideanSpace ℝ (Fin 3))}

/-- The points with radius in `J` off `F × {1/2}` and `(C ∪ Z) × [1/2, ∞)`, together with those
of `W × {1/2}`. -/
def cutComplement (J : Set ℝ) (F C Z W : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | ‖y‖ ∈ J} \ (radialChart '' ((C ∪ Z) ×ˢ Ici (1 / 2) ∪ F ×ˢ {1 / 2}) \
    radialChart '' (W ×ˢ {1 / 2}))

/-- In radial coordinates of radius above `1/2` the space is the complement of `C ∪ Z`. -/
theorem radialChart_mem_cutComplement_iff {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hr : 1 / 2 < r) :
    radialChart (x, r) ∈ cutComplement J F C Z W ↔ r ∈ J ∧ x ∉ C ∪ Z := by
  have hr0 : 0 < r := by linarith
  simp only [cutComplement, mem_sdiff, mem_ofPred_eq, norm_radialChart x hr0.le]
  refine and_congr_right fun _ => ⟨fun h hx => h ⟨⟨(x, r), Or.inl ⟨hx, hr.le⟩, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨⟨x', r'⟩, ⟨-, hr' : r' = 1 / 2⟩, he⟩
    have := (radialChart_injOn (by linarith) hr0 he).2
    linarith
  · rintro hx ⟨⟨⟨x', r'⟩, h, he⟩, -⟩
    rcases h with ⟨hx', hr' : 1 / 2 ≤ r'⟩ | ⟨-, hr' : r' = 1 / 2⟩
    · exact hx ((radialChart_injOn (by linarith) hr0 he).1 ▸ hx')
    · have := (radialChart_injOn (by linarith) hr0 he).2
      linarith

/-- Cut along the radii at least `1/2` over `F \ W`, the space is star-shaped about the
centre. -/
theorem starConvex_cut (hJ : ∀ r ∈ J, ∀ r', 0 ≤ r' → r' ≤ r → r' ∈ J) (hWZ : W ⊆ Z) :
    StarConvex ℝ 0 (cutComplement J F C Z W \
      {y | 1 / 2 ≤ ‖y‖ ∧ ∃ x ∈ F \ W, radialChart (x, ‖y‖) = y}) := by
  intro y hy a b ha hb hab
  rw [smul_zero, zero_add]
  rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with rfl | hb1
  · rwa [one_smul]
  have hn : ‖b • y‖ = b * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  -- a point over `x` at radius at least `1/2` comes from a greater radius over `x`
  have key : ∀ x r, 1 / 2 ≤ r → radialChart (x, r) = b • y →
      0 < b ∧ r < ‖y‖ ∧ radialChart (x, ‖y‖) = y := by
    intro x r hr he
    have h1 : r = b * ‖y‖ := by rw [← hn, ← he, norm_radialChart x (by linarith)]
    have hb0 : 0 < b := by
      rcases hb.eq_or_lt with rfl | h
      · rw [zero_mul] at h1; linarith
      · exact h
    have hy0 : 0 < ‖y‖ := by
      rcases (norm_nonneg y).eq_or_lt with h | h
      · rw [← h, mul_zero] at h1; linarith
      · exact h
    refine ⟨hb0, by nlinarith, ?_⟩
    have h2 : b⁻¹ • radialChart (x, r) = y := by
      rw [he, smul_smul, inv_mul_cancel₀ hb0.ne', one_smul]
    rwa [smul_radialChart, h1, ← mul_assoc, inv_mul_cancel₀ hb0.ne', one_mul] at h2
  have hbad : ∀ x r, 1 / 2 ≤ r → radialChart (x, r) = b • y → x ∉ C ∪ Z ∧ x ∉ F \ W := by
    intro x r hr he
    obtain ⟨-, hlt, hxy⟩ := key x r hr he
    refine ⟨fun hx => ?_, fun hx => hy.2 ⟨by linarith, x, hx, hxy⟩⟩
    exact ((radialChart_mem_cutComplement_iff (hr.trans_lt hlt)).1 (hxy ▸ hy.1)).2 hx
  refine ⟨⟨hJ _ hy.1.1 _ (norm_nonneg _) ?_, ?_⟩, ?_⟩
  · rw [hn]; nlinarith [norm_nonneg y]
  · rintro ⟨⟨⟨x, r⟩, h, he⟩, hW⟩
    rcases h with ⟨hx, hr⟩ | ⟨hx, hr : r = 1 / 2⟩
    · exact (hbad x r hr he).1 hx
    · refine (hbad x r hr.ge he).2 ⟨hx, fun hxW => ?_⟩
      exact (hbad x r hr.ge he).1 (Or.inr (hWZ hxW))
  · rintro ⟨h, x, hx, he⟩
    exact (hbad x _ h he).2 hx

/-- A space that a two-sided collar of a path connected set cuts into a contractible space is
path connected with infinite cyclic fundamental group. -/
theorem fundamentalGroup_of_collar {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [PathConnectedSpace B] {Ψ : B × ℝ → X} (hΨ : IsOpenEmbedding Ψ) {U : Set X} (hUo : IsOpen U)
    [ContractibleSpace U] (hcut : Uᶜ = Ψ '' {z | z.2 = 0}) :
    PathConnectedSpace X ∧ ∀ x : X, Nonempty (FundamentalGroup X x ≃* Multiplicative ℤ) := by
  have hoff : ∀ (b : B) (t : ℝ), t ≠ 0 → Ψ (b, t) ∈ U := by
    intro b t ht
    by_contra h
    obtain ⟨z, hz, hzb⟩ := hcut.subset h
    exact ht ((congrArg Prod.snd (hΨ.injective hzb)).symm.trans hz)
  have hUc : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  let ip : C(B, U) := ⟨fun b => ⟨Ψ (b, 1), hoff b 1 one_ne_zero⟩,
    (hΨ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let im : C(B, U) := ⟨fun b => ⟨Ψ (b, -1), hoff b (-1) (by norm_num)⟩,
    (hΨ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  -- the whole space is path connected
  have hXc : PathConnectedSpace X := by
    refine pathConnectedSpace_iff_univ.2 ⟨(ip b₀ : X), mem_univ _, fun {y} _ => ?_⟩
    rw [joinedIn_univ]
    by_cases hy : y ∈ U
    · exact (hUc.joinedIn _ (ip b₀).2 y hy).joined
    · obtain ⟨⟨b, t⟩, -, rfl⟩ := hcut.subset hy
      exact ((hUc.joinedIn _ (ip b₀).2 _ (hoff b 1 one_ne_zero)).joined).trans
        ⟨((Path.refl b).prod (PathConnectedSpace.somePath 1 t)).map hΨ.continuous⟩
  refine ⟨hXc, fun x => ?_⟩
  let u₀ : U := ip b₀
  have δp : Path u₀ (ip b₀) := Path.refl _
  have δm : Path u₀ (im b₀) := PathConnectedSpace.somePath _ _
  obtain ⟨θ, -, hθ⟩ := VanKampen.exists_monoidHom_of_collar hΨ hUo hUc hcut ip im (fun _ => rfl)
    (fun _ => rfl) δp δm (1 : FundamentalGroup U u₀ →* Multiplicative ℤ) (Multiplicative.ofAdd 1)
    (fun β => by simp)
  set s := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (VanKampen.crossLoop hΨ.continuous ip im (fun _ => rfl) (fun _ => rfl) δp δm)) with hs
  have hid : (zpowersHom (FundamentalGroup X (u₀ : X)) s).comp θ = MonoidHom.id _ := by
    refine VanKampen.monoidHom_ext_of_collar hΨ hUo hUc hcut ip im (fun _ => rfl) (fun _ => rfl)
      δp δm ?_ ?_
    · refine MonoidHom.ext fun γ => ?_
      rw [Subsingleton.elim γ 1, map_one, map_one]
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply, ← hs, hθ]
      simp
  have hid' : θ.comp (zpowersHom (FundamentalGroup X (u₀ : X)) s) = MonoidHom.id _ := by
    refine MonoidHom.ext_mint ?_
    simp [hθ]
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (u₀ : X)).trans
    (MonoidHom.toMulEquiv θ _ hid hid')⟩

/-- **The group of the complement of a pushed surface is infinite cyclic.** -/
theorem fundamentalGroup_cutComplement (hJ : ∀ r ∈ J, ∀ r', 0 ≤ r' → r' ≤ r → r' ∈ J)
    {R : ℝ} (hR : R ∈ J) (hR2 : 1 / 2 < R) (hF : IsCompact F) (hC : IsCompact C)
    (hZ : IsCompact Z) (hW : IsOpen W) (hWZ : W ⊆ Z)
    (Φ : ↥(F \ (C ∪ Z)) × ℝ → ↥((C ∪ Z)ᶜ)) (hΦ : IsOpenEmbedding Φ)
    (hΦ0 : ∀ p, ((Φ (p, 0) : ↥((C ∪ Z)ᶜ)) : EuclideanSpace ℝ (Fin 3)) = p)
    (hB : IsPathConnected (F \ (C ∪ Z))) :
    IsPathConnected (cutComplement J F C Z W) ∧
      ∀ x : ↥(cutComplement J F C Z W),
        Nonempty (FundamentalGroup ↥(cutComplement J F C Z W) x ≃* Multiplicative ℤ) := by
  set X := cutComplement J F C Z W with hX
  set K : Set (EuclideanSpace ℝ (Fin 4)) :=
    {y | 1 / 2 ≤ ‖y‖ ∧ ∃ x ∈ F \ W, radialChart (x, ‖y‖) = y} with hK
  have hJ' : ∀ r ∈ J ∩ Ioi (1 / 2 : ℝ), 0 < r := fun r hr => (by norm_num : (0 : ℝ) < 1 / 2).trans
    hr.2
  -- the part over the open radii, as a space
  let e : ↥((C ∪ Z)ᶜ) × ↥(J ∩ Ioi (1 / 2 : ℝ)) → X := fun q =>
    ⟨radialChart (q.1, q.2), (radialChart_mem_cutComplement_iff q.2.2.2).2 ⟨q.2.2.1, q.1.2⟩⟩
  have hcont : Continuous radialChart :=
    continuous_snd.smul (continuous_subtype_val.comp (continuous_stereoInv.comp continuous_fst))
  have hec : Continuous e := (hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have he : IsOpenEmbedding e := by
    refine ⟨IsEmbedding.of_comp hec continuous_subtype_val ?_, ?_⟩
    · have h1 : IsEmbedding fun q : ↥((C ∪ Z)ᶜ) × ↥(J ∩ Ioi (1 / 2 : ℝ)) =>
          (⟨(q.1, q.2), mem_univ _, hJ' _ q.2.2⟩ : radialChart.source) :=
        IsEmbedding.codRestrict (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
          radialChart.source (fun q => ⟨mem_univ _, hJ' _ q.2.2⟩)
      have h2 := IsEmbedding.subtypeVal.comp
        (radialChart.toHomeomorphSourceTarget.isEmbedding.comp h1)
      exact h2
    · have h2 : range e = Subtype.val ⁻¹' (radialChart '' ((C ∪ Z)ᶜ ×ˢ Ioi (1 / 2))) := by
        ext y
        constructor
        · rintro ⟨q, rfl⟩
          exact ⟨(q.1, q.2), ⟨q.1.2, q.2.2.2⟩, rfl⟩
        · rintro ⟨⟨x, r⟩, ⟨hx, hr : 1 / 2 < r⟩, hxy⟩
          refine ⟨(⟨x, hx⟩, ⟨r, ?_, hr⟩), Subtype.ext hxy⟩
          exact ((radialChart_mem_cutComplement_iff hr).1 (hxy ▸ y.2)).1
      rw [h2]
      refine (radialChart.isOpen_image_of_subset_source ?_ ?_).preimage continuous_subtype_val
      · exact (hC.union hZ).isClosed.isOpen_compl.prod isOpen_Ioi
      · exact fun q hq => ⟨mem_univ _, lt_trans (by norm_num) (show 1 / 2 < q.2 from hq.2)⟩
  let Ψ : (↥(F \ (C ∪ Z)) × ↥(J ∩ Ioi (1 / 2 : ℝ))) × ℝ → X := fun q =>
    e (Φ (q.1.1, q.2), q.1.2)
  have hΨ : IsOpenEmbedding Ψ := by
    refine he.comp ((hΦ.prodMap IsOpenEmbedding.id).comp
      (g := Prod.map Φ id) (f := fun q : (↥(F \ (C ∪ Z)) × ↥(J ∩ Ioi (1 / 2 : ℝ))) × ℝ =>
        ((q.1.1, q.2), q.1.2)) ?_)
    exact (((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr
      (Homeomorph.prodComm _ _))).trans (Homeomorph.prodAssoc _ _ _).symm).isOpenEmbedding
  -- the cut
  set U : Set X := {y | (y : EuclideanSpace ℝ (Fin 4)) ∉ K} with hU
  have hKcl : IsClosed K := by
    have hcl : IsClosed (F \ W) := hF.isClosed.sdiff hW
    have : K = {y | 1 / 2 ≤ ‖y‖} ∩ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) ⁻¹'
        ((fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' (F \ W)) := by
      ext y
      refine and_congr_right fun (hy : 1 / 2 ≤ ‖y‖) => exists_congr fun x => and_congr_right
        fun _ => ?_
      have hy0 : ‖y‖ ≠ 0 := by linarith
      simp only [radialChart_apply, eq_inv_smul_iff₀ hy0]
    rw [this]
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (isClosed_le continuous_const
      continuous_norm) ((hF.of_isClosed_subset hcl sdiff_subset).image
        (continuous_subtype_val.comp continuous_stereoInv)).isClosed
    exact (continuous_norm.continuousOn.inv₀ fun y (hy : 1 / 2 ≤ ‖y‖) => by linarith).smul
      continuousOn_id
  have hUo : IsOpen U := hKcl.isOpen_compl.preimage continuous_subtype_val
  have hcut : Uᶜ = Ψ '' {z | z.2 = 0} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hr, x, hx, hxy⟩ := not_not.1 hy
      have hr' : 1 / 2 < ‖(y : EuclideanSpace ℝ (Fin 4))‖ := by
        refine hr.lt_of_ne fun heq => y.2.2 ⟨⟨(x, _), Or.inr ⟨hx.1, heq.symm⟩, hxy⟩, ?_⟩
        rintro ⟨⟨x', r'⟩, ⟨hx', hr' : r' = 1 / 2⟩, he'⟩
        exact hx.2 ((radialChart_injOn (by linarith) (by linarith) (he'.trans hxy.symm)).1 ▸ hx')
      obtain ⟨hJy, hxCZ⟩ := (radialChart_mem_cutComplement_iff hr').1 (hxy.symm ▸ y.2)
      refine ⟨((⟨x, hx.1, hxCZ⟩, ⟨_, hJy, hr'⟩), 0), rfl, Subtype.ext ?_⟩
      show radialChart ((Φ (⟨x, _⟩, 0) : EuclideanSpace ℝ (Fin 3)), _) = _
      rw [hΦ0]
      exact hxy
    · rintro ⟨⟨⟨p, r⟩, t⟩, ht, rfl⟩
      obtain rfl : t = 0 := ht
      refine not_not.2 ?_
      have hn : ‖((Ψ ((p, r), 0) : X) : EuclideanSpace ℝ (Fin 4))‖ = r :=
        norm_radialChart _ (hJ' _ r.2).le
      refine ⟨hn.symm ▸ r.2.2.le, p, ⟨p.2.1, fun h => p.2.2 (Or.inr (hWZ h))⟩, ?_⟩
      rw [hn]
      show radialChart _ = radialChart _
      rw [hΦ0]
  -- the cut space is star-shaped
  have h0X : (0 : EuclideanSpace ℝ (Fin 4)) ∈ X \ K := by
    refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
    · rw [mem_ofPred_eq, norm_zero]
      exact hJ R hR 0 le_rfl (by linarith)
    · rintro ⟨⟨⟨x, r⟩, h, he⟩, -⟩
      have hr : 1 / 2 ≤ r := by
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        exacts [h, (show r = 1 / 2 from h).ge]
      have := norm_radialChart x (show 0 ≤ r by linarith)
      rw [he, norm_zero] at this
      linarith
    · have : (1 : ℝ) / 2 ≤ ‖(0 : EuclideanSpace ℝ (Fin 4))‖ := h.1
      norm_num at this
  have hcontr : ContractibleSpace U := by
    have := (starConvex_cut (F := F) (C := C) hJ hWZ).contractibleSpace ⟨0, h0X⟩
    let h : U ≃ₜ ↥(X \ K) :=
      { toFun := fun u => ⟨u.1, u.1.2, u.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact h.contractibleSpace
  have hBr : PathConnectedSpace ↥(F \ (C ∪ Z)) := isPathConnected_iff_pathConnectedSpace.1 hB
  have hIr : PathConnectedSpace ↥(J ∩ Ioi (1 / 2 : ℝ)) := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    have hoc : (J ∩ Ioi (1 / 2 : ℝ)).OrdConnected := ⟨fun a ha b hb c hc =>
      ⟨hJ b hb.1 c (by linarith [hc.1, show 1 / 2 < a from ha.2]) hc.2,
        lt_of_lt_of_le (show 1 / 2 < a from ha.2) hc.1⟩⟩
    exact hoc.convex.isPathConnected ⟨R, hR, hR2⟩
  obtain ⟨hXc, hg⟩ := fundamentalGroup_of_collar hΨ hUo hcut
  exact ⟨isPathConnected_iff_pathConnectedSpace.2 hXc, hg⟩

end TopologicalFour.InfiniteCyclic
