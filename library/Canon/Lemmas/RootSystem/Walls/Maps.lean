/-
The maps of the linkage relation of a Cartan datum, and how they move the walls.
-/
import Canon.Lemmas.RootSystem.Walls.Defs
import Canon.Lemmas.RootSystem.Voronoi
import Canon.Lemmas.RootSystem.CorootMarks
import Canon.Lemmas.RootSystem.AffineWeylNormalForm
import Canon.Lemmas.RootSystem.WeylProductZeros
import Canon.Lemmas.QuantumInvariant.IndexQuotient

/-!
# The maps of the linkage relation and the walls

Let `C` be a Cartan datum and `ℓ` a natural number.  The linkage relation at `ℓ`
(`QuantumGroup.CartanDatum.IsLinkedAt`) is the orbit relation, on weights shifted by `ρ`, of the
maps `v ↦ w v + ∑ i, c i • α_i` of the weight lattice with `w` in the Weyl group and
`ℓ ∣ c i * d i` for all `i`.  This file treats these maps as functions
(`QuantumGroup.CartanDatum.linkageMaps`): they are closed under composition and inverses,
contain the reflections in the walls, are isometries, and permute the walls.

A map of the linkage may send a positive root to a negative one.  So the walls are taken here
with a sign: a signed wall is a pair `(β, n)` of a root `β` of any sign and an integer `n` with
`2 ℓ ∣ n * (β, β)`; the pairs `(β, n)` and `(-β, -n)` give the same hyperplane
`⟨v, β^∨⟩ = n` with the two sides exchanged.

* `exists_corootPairing_apply_of_mem_linkageMaps`: transport of a signed wall by a map.
* `notSeparatedAt_iff_forall_mem_roots`, `isRegularAt_iff_forall_mem_roots`: the relations of
  `Walls/Defs.lean` in terms of signed walls.
* `NotSeparatedAt.dotAction`, `IsRegularAt.dotAction`: invariance under the maps.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The maps of the weight lattice of the linkage relation at `ℓ`: the maps
`v ↦ w v + ∑ i, c i • α_i` with `w` in the Weyl group and `ℓ ∣ c i * d i` for all `i`. -/
def linkageMaps (ℓ : ℕ) : Set ((I → ℤ) → (I → ℤ)) :=
  {g | ∃ w ∈ C.weylGroup, ∃ c : I → ℤ, (∀ i, (ℓ : ℤ) ∣ c i * (C.d i : ℤ)) ∧
    ∀ v, g v = w v + C.toWeight c}

variable {C} {ℓ : ℕ}

/-! ### Pairings with the coroots of roots -/

/-- The pairing with the coroot of a root is subtractive in the weight. -/
theorem corootPairing_sub_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) (x y : I → ℤ) :
    C.corootPairing β (x - y) = C.corootPairing β x - C.corootPairing β y := by
  have h := C.corootPairing_add_of_mem_roots hβ (x - y) y
  rw [sub_add_cancel] at h
  linarith

/-- The pairing with the coroot of a root is homogeneous in the weight. -/
theorem corootPairing_smul_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) (t : ℤ) (x : I → ℤ) :
    C.corootPairing β (t • x) = t * C.corootPairing β x := by
  apply Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne'
  rw [mul_assoc, C.corootPairing_mul_rootNorm hβ, C.corootPairing_mul_rootNorm hβ,
    form_smul_right]
  ring

/-- The pairing with the coroot of the opposite root. -/
theorem corootPairing_neg_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) (x : I → ℤ) :
    C.corootPairing (-β) x = -C.corootPairing β x := by
  have h1 := C.corootPairing_mul_rootNorm hβ x
  have h2 := C.corootPairing_mul_rootNorm (neg_mem_roots hβ) x
  rw [rootNorm_neg, form_neg_left] at h2
  refine Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne' ?_
  rw [h2, neg_mul, h1, mul_neg]

/-- A point lies on a signed wall of the root `β` exactly when `ℓ` divides `(β, v)`. -/
theorem natCast_dvd_form_iff_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) (v : I → ℤ) :
    (ℓ : ℤ) ∣ C.form β v ↔ 2 * (ℓ : ℤ) ∣ C.corootPairing β v * C.rootNorm β := by
  rw [C.corootPairing_mul_rootNorm hβ]
  exact (mul_dvd_mul_iff_left two_ne_zero).symm

/-- The translations of the linkage move a point by whole walls. -/
theorem two_mul_dvd_corootPairing_toWeight_mul_rootNorm {β : I → ℤ} (hβ : β ∈ C.roots)
    {c : I → ℤ} (hc : ∀ i, (ℓ : ℤ) ∣ c i * (C.d i : ℤ)) :
    2 * (ℓ : ℤ) ∣ C.corootPairing β (C.toWeight c) * C.rootNorm β :=
  (natCast_dvd_form_iff_of_mem_roots hβ _).mp (C.dvd_form_toWeight hc β)


/-! ### Signed walls -/

/-- A signed wall is a wall, or its opposite is one. -/
theorem isWallAt_or_isWallAt_neg (hC : C.IsFiniteType) {β : I → ℤ} (hβ : β ∈ C.roots) {n : ℤ}
    (hn : 2 * (ℓ : ℤ) ∣ n * C.rootNorm β) : C.IsWallAt ℓ β n ∨ C.IsWallAt ℓ (-β) (-n) := by
  rcases hC.nonneg_or_nonpos_of_mem_roots hβ with h | h
  · exact Or.inl ⟨⟨hβ, h⟩, hn⟩
  · refine Or.inr ⟨⟨neg_mem_roots hβ, neg_nonneg.mpr h⟩, ?_⟩
    rw [rootNorm_neg, neg_mul]
    exact (dvd_neg).mpr hn

/-- No wall separates two weights strictly exactly when no signed wall has the first strictly
below and the second strictly above. -/
theorem notSeparatedAt_iff_forall_mem_roots (hC : C.IsFiniteType) {x y : I → ℤ} :
    C.NotSeparatedAt ℓ x y ↔ ∀ β ∈ C.roots, ∀ n : ℤ, 2 * (ℓ : ℤ) ∣ n * C.rootNorm β →
      C.corootPairing β (x + C.rho) < n → C.corootPairing β (y + C.rho) ≤ n := by
  constructor
  · intro h β hβ n hn hx
    rcases isWallAt_or_isWallAt_neg hC hβ hn with hw | hw
    · exact h.le_of_gt hw hx
    · have h1 := h.le_of_lt hw (by rw [corootPairing_neg_of_mem_roots hβ]; linarith)
      rw [corootPairing_neg_of_mem_roots hβ] at h1
      linarith
  · intro H β n hw
    refine ⟨fun h => absurd (H β hw.1.1 n hw.2 h.1) (not_le.mpr h.2), fun h => ?_⟩
    have h1 := H (-β) (neg_mem_roots hw.1.1) (-n)
      (by rw [rootNorm_neg, neg_mul]; exact (dvd_neg).mpr hw.2)
      (by rw [corootPairing_neg_of_mem_roots hw.1.1]; linarith [h.2])
    rw [corootPairing_neg_of_mem_roots hw.1.1] at h1
    linarith [h.1]

/-- A weight is regular exactly when it lies on no signed wall. -/
theorem isRegularAt_iff_forall_mem_roots (hC : C.IsFiniteType) {x : I → ℤ} :
    C.IsRegularAt ℓ x ↔ ∀ β ∈ C.roots, ∀ n : ℤ, 2 * (ℓ : ℤ) ∣ n * C.rootNorm β →
      C.corootPairing β (x + C.rho) ≠ n := by
  constructor
  · intro h β hβ n hn
    rcases isWallAt_or_isWallAt_neg hC hβ hn with hw | hw
    · exact h β n hw
    · have h1 := h (-β) (-n) hw
      rw [corootPairing_neg_of_mem_roots hβ] at h1
      exact fun h2 => h1 (by rw [h2])
  · exact fun H β n hw => H β hw.1.1 n hw.2

/-! ### Reflections -/

/-- The reflection in a hyperplane of a root exchanges its two sides. -/
theorem corootPairing_wallReflection {β : I → ℤ} (hβ : β ∈ C.roots) (n : ℤ) (v : I → ℤ) :
    C.corootPairing β (C.wallReflection β n v) - n = -(C.corootPairing β v - n) := by
  rw [wallReflection, corootPairing_sub_of_mem_roots hβ, corootPairing_smul_of_mem_roots hβ,
    corootPairing_toWeight_self hβ]
  ring

/-- The reflection in a hyperplane of a root is an involution. -/
theorem wallReflection_wallReflection {β : I → ℤ} (hβ : β ∈ C.roots) (n : ℤ) (v : I → ℤ) :
    C.wallReflection β n (C.wallReflection β n v) = v := by
  have h := corootPairing_wallReflection hβ n v
  rw [wallReflection, h, wallReflection, neg_smul]
  abel

variable [DecidableEq I]

/-- The square length of a weight of a datum of finite type is not negative. -/
theorem scaledWeightForm_self_nonneg (hC : C.IsFiniteType) (v : I → ℤ) :
    0 ≤ C.scaledWeightForm v v := by
  have hγ : C.toWeight (C.cartan.adjugate.mulVec v) = C.index • v := by
    rw [toWeight_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, index, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have h1 := C.scaledWeightForm_toWeight_left (C.cartan.adjugate.mulVec v) v
  rw [hγ, scaledWeightForm_smul_left] at h1
  have h2 : C.index * C.form (C.cartan.adjugate.mulVec v) v =
      C.rootNorm (C.cartan.adjugate.mulVec v) := by
    rw [rootNorm, hγ, form_smul_right]
  have h3 := hC.rootNorm_nonneg (C.cartan.adjugate.mulVec v)
  rw [← h2, ← h1] at h3
  exact nonneg_of_mul_nonneg_right h3 (C.index_pos hC)

/-! ### The maps of the linkage -/

omit [DecidableEq I] in
/-- The identity is a map of the linkage. -/
theorem id_mem_linkageMaps : (fun v : I → ℤ => v) ∈ C.linkageMaps ℓ :=
  ⟨1, one_mem _, 0, fun i => by simp, fun v => by simp [toWeight_zero]⟩

omit [DecidableEq I] in
/-- The maps of the linkage are closed under composition. -/
theorem comp_mem_linkageMaps {g h : (I → ℤ) → (I → ℤ)} (hg : g ∈ C.linkageMaps ℓ)
    (hh : h ∈ C.linkageMaps ℓ) : (fun v => g (h v)) ∈ C.linkageMaps ℓ := by
  obtain ⟨w, hw, c, hc, hgv⟩ := hg
  obtain ⟨w', hw', c', hc', hhv⟩ := hh
  obtain ⟨c'', hc'', hwc⟩ := C.exists_apply_toWeight_eq_of_dvd hw hc'
  refine ⟨w * w', mul_mem hw hw', c'' + c, fun i => ?_, fun v => ?_⟩
  · rw [Pi.add_apply, add_mul]
    exact dvd_add (hc'' i) (hc i)
  · show g (h v) = _
    rw [hgv, hhv, map_add, hwc, toWeight_add, LinearEquiv.mul_apply]
    abel

omit [DecidableEq I] in
/-- Every map of the linkage has an inverse among the maps of the linkage. -/
theorem exists_inverse_of_mem_linkageMaps {g : (I → ℤ) → (I → ℤ)} (hg : g ∈ C.linkageMaps ℓ) :
    ∃ g' ∈ C.linkageMaps ℓ, (∀ v, g' (g v) = v) ∧ ∀ v, g (g' v) = v := by
  obtain ⟨w, hw, c, hc, hgv⟩ := hg
  obtain ⟨c₁, hc₁, hwc⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw) (c := -c)
    fun i => by rw [Pi.neg_apply, neg_mul]; exact (dvd_neg).mpr (hc i)
  refine ⟨fun v => w⁻¹ v + C.toWeight c₁, ⟨w⁻¹, inv_mem hw, c₁, hc₁, fun _ => rfl⟩,
    fun v => ?_, fun v => ?_⟩
  · show w⁻¹ (g v) + C.toWeight c₁ = v
    rw [hgv, ← hwc, ← map_add, toWeight_neg, add_assoc, add_neg_cancel, add_zero]
    exact w.symm_apply_apply v
  · show g (w⁻¹ v + C.toWeight c₁) = v
    have h1 : w (w⁻¹ v) = v := w.apply_symm_apply v
    have h2 : w (w⁻¹ (C.toWeight c)) = C.toWeight c := w.apply_symm_apply _
    rw [hgv, map_add, ← hwc, toWeight_neg, map_neg, map_neg, h1, h2]
    abel

omit [DecidableEq I] in
/-- Two weights are linked exactly when a map of the linkage, acting by the dot action, sends
the first to the second. -/
theorem isLinkedAt_iff_exists_mem_linkageMaps {x y : I → ℤ} :
    C.IsLinkedAt ℓ x y ↔ ∃ g ∈ C.linkageMaps ℓ, y = C.dotAction g x := by
  constructor
  · rintro ⟨w, hw, c, hc, h⟩
    exact ⟨fun v => w v + C.toWeight c, ⟨w, hw, c, hc, fun _ => rfl⟩, eq_sub_of_add_eq h⟩
  · rintro ⟨g, ⟨w, hw, c, hc, hgv⟩, h⟩
    refine ⟨w, hw, c, hc, ?_⟩
    rw [h, dotAction, hgv]
    abel

/-- The reflection in a signed wall is a map of the linkage. -/
theorem wallReflection_mem_linkageMaps {β : I → ℤ} (hβ : β ∈ C.roots) {n : ℤ}
    (hn : 2 * (ℓ : ℤ) ∣ n * C.rootNorm β) : C.wallReflection β n ∈ C.linkageMaps ℓ := by
  obtain ⟨w, hw, hwv⟩ := C.exists_mem_weylGroup_apply_eq_sub hβ
  obtain ⟨j, hj, hdvd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  refine ⟨w, hw, n • β, fun i => ?_, fun v => ?_⟩
  · have h1 : (ℓ : ℤ) ∣ n * C.d j := by
      rw [hj] at hn
      exact (mul_dvd_mul_iff_left (two_ne_zero (α := ℤ))).mp ⟨hn.choose, by
        have := hn.choose_spec
        linarith⟩
    obtain ⟨k, hk⟩ := hdvd (Pi.single i 1)
    have h2 : C.form β (Pi.single i 1) = β i * C.d i := by
      simp [form, Pi.single_apply]
    rw [h2] at hk
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, hk, ← mul_assoc]
    exact Dvd.dvd.mul_right h1 k
  · rw [hwv, wallReflection, toWeight_smul, sub_smul]
    abel

/-- An element of the Weyl group sends a root to a root, with the forms. -/
theorem exists_mem_roots_form_apply {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup)
    {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ γ ∈ C.roots, C.rootNorm γ = C.rootNorm β ∧ ∀ z, C.form γ (w z) = C.form β z := by
  refine C.weylGroup_induction (p := fun w => ∃ γ ∈ C.roots, C.rootNorm γ = C.rootNorm β ∧
    ∀ z, C.form γ (w z) = C.form β z) ⟨β, hβ, rfl, fun _ => rfl⟩ ?_ hw
  rintro j w - ⟨γ, hγ, hnorm, hform⟩
  refine ⟨C.rootReflection j γ, C.rootReflection_mem_roots j hγ, ?_, fun z => ?_⟩
  · rw [rootNorm_rootReflection, hnorm]
  · rw [form_rootReflection, LinearEquiv.mul_apply, simpleReflectionEquiv_apply,
      C.simpleReflection_involutive j, hform]

/-- **Transport of walls.**  A map `g` of the linkage sends the signed wall `(β, n)` to a signed
wall `(β', n')`, with the sides: the affine function `⟨·, β'^∨⟩ - n'` composed with `g` is
`⟨·, β^∨⟩ - n`. -/
theorem exists_corootPairing_apply_of_mem_linkageMaps {g : (I → ℤ) → (I → ℤ)}
    (hg : g ∈ C.linkageMaps ℓ) {β : I → ℤ} (hβ : β ∈ C.roots) {n : ℤ}
    (hn : 2 * (ℓ : ℤ) ∣ n * C.rootNorm β) :
    ∃ β' ∈ C.roots, ∃ n' : ℤ, 2 * (ℓ : ℤ) ∣ n' * C.rootNorm β' ∧
      ∀ v, C.corootPairing β' (g v) - n' = C.corootPairing β v - n := by
  obtain ⟨w, hw, c, hc, hgv⟩ := hg
  obtain ⟨γ, hγ, hnorm, hform⟩ := exists_mem_roots_form_apply hw hβ
  refine ⟨γ, hγ, n + C.corootPairing γ (C.toWeight c), ?_, fun v => ?_⟩
  · rw [add_mul, hnorm]
    refine dvd_add hn ?_
    rw [← hnorm]
    exact two_mul_dvd_corootPairing_toWeight_mul_rootNorm hγ hc
  · have h1 : C.corootPairing γ (w v) = C.corootPairing β v := by
      rw [corootPairing, corootPairing, hform, hnorm]
    rw [hgv, C.corootPairing_add_of_mem_roots hγ, h1]
    ring

/-- The maps of the linkage, acting by the dot action, preserve the relation of not being
separated by a wall. -/
theorem NotSeparatedAt.dotAction (hC : C.IsFiniteType) {x y : I → ℤ}
    (h : C.NotSeparatedAt ℓ x y) {g : (I → ℤ) → (I → ℤ)} (hg : g ∈ C.linkageMaps ℓ) :
    C.NotSeparatedAt ℓ (C.dotAction g x) (C.dotAction g y) := by
  rw [notSeparatedAt_iff_forall_mem_roots hC] at h ⊢
  intro β hβ n hn hx
  obtain ⟨g', hg', hg'g, hgg'⟩ := exists_inverse_of_mem_linkageMaps hg
  obtain ⟨β', hβ', n', hn', hv⟩ := exists_corootPairing_apply_of_mem_linkageMaps hg' hβ hn
  have hx' := hv (g (x + C.rho))
  have hy' := hv (g (y + C.rho))
  rw [hg'g] at hx' hy'
  rw [CartanDatum.dotAction, sub_add_cancel] at hx ⊢
  have h1 := h β' hβ' n' hn' (by linarith)
  linarith

/-- The maps of the linkage, acting by the dot action, preserve the regular weights. -/
theorem IsRegularAt.dotAction (hC : C.IsFiniteType) {x : I → ℤ} (h : C.IsRegularAt ℓ x)
    {g : (I → ℤ) → (I → ℤ)} (hg : g ∈ C.linkageMaps ℓ) :
    C.IsRegularAt ℓ (C.dotAction g x) := by
  rw [isRegularAt_iff_forall_mem_roots hC] at h ⊢
  intro β hβ n hn hx
  obtain ⟨g', hg', hg'g, hgg'⟩ := exists_inverse_of_mem_linkageMaps hg
  obtain ⟨β', hβ', n', hn', hv⟩ := exists_corootPairing_apply_of_mem_linkageMaps hg' hβ hn
  have hx' := hv (g (x + C.rho))
  rw [hg'g] at hx'
  rw [CartanDatum.dotAction, sub_add_cancel] at hx
  exact h β' hβ' n' hn' (by linarith)

/-- The maps of the linkage are isometries. -/
theorem scaledWeightForm_apply_sub_apply {g : (I → ℤ) → (I → ℤ)} (hg : g ∈ C.linkageMaps ℓ)
    (u v : I → ℤ) :
    C.scaledWeightForm (g u - g v) (g u - g v) = C.scaledWeightForm (u - v) (u - v) := by
  obtain ⟨w, hw, c, -, hgv⟩ := hg
  have h : g u - g v = w (u - v) := by
    rw [hgv, hgv, map_sub]
    abel
  rw [h, C.scaledWeightForm_apply_apply_of_mem_weylGroup hw]

end CartanDatum

end QuantumGroup
