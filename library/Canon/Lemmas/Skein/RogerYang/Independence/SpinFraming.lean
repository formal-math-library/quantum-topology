/-
The lift to `SL(2, ℝ)` of the deck group of a triangulated surface at a decorated point.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.Point
import Canon.Lemmas.Teichmuller.Penner.DecoratedPoint

/-!
# The spin framing of a decorated point

Let horocycle vectors model a decorated point of a triangulated punctured surface, and let `Γ` be
a lift of the uniformising group to `SL(2, ℝ)` without `-1` that contains minus a shear at every
cusp. Then every deck transformation has exactly one matrix in `Γ`; it moves the vectors up to
sign as the deck transformation moves their cusps, and a generator of the stabiliser of a cusp
reverses the vector of the cusp.

## Main statements

* `Teichmuller.IsVectorModel.exists_spinFraming`: the homomorphism to `Γ`.
* `Teichmuller.IsVectorModel.exists_baseSign`: its signs on the vectors.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation Teichmuller
open scoped MatrixGroups

namespace Teichmuller

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {π : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G π cusp ι}
  {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j} {Γ : Subgroup SL(2, ℝ)}

/-- A matrix of minus the identity changes the sign of a vector. -/
theorem mobVec_neg_matrix (A : SL(2, ℝ)) (v : ℝ × ℝ) : mobVec (-A) v = -mobVec A v := by
  simp only [mobVec, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Prod.neg_mk,
    Prod.mk.injEq]
  constructor <;> ring

/-- A deck transformation that fixes the vector of a cusp up to sign fixes the cusp. -/
theorem IsVectorModel.smul_eq_of_vector (hm : IsVectorModel T j u Φ x) {c d : C}
    (h : u d = u c ∨ u d = -u c) : d = c := by
  by_contra hne
  have e : map Φ (cusp d) = map Φ (cusp c) := by
    rw [hm.map_cusp, hm.map_cusp]
    rcases h with h | h <;> simp [h, horoHeight_neg]
  have hd := T.cusp_neBot d
  have := (T.disjoint_cusp d c hne).eq_bot
  rw [(map_inj Φ.injective).1 e, inf_idem] at this
  exact (T.cusp_neBot c).ne this

/-- A matrix of a deck transformation is a symmetry of the projection. -/
theorem IsVectorModel.proj_smul (hm : IsVectorModel T j u Φ x) {a : G} {N : SL(2, ℝ)}
    (hN : ∀ c, mobVec N (u c) = u (a • c) ∨ mobVec N (u c) = -u (a • c)) (z : ℍ) :
    π (Φ.symm (N • z)) = π (Φ.symm z) := by
  have e := hm.map_smul a N hN (Φ.symm z)
  rw [Φ.apply_symm_apply] at e
  rw [← e, Φ.symm_apply_apply]
  exact T.isQuotientCoveringMap.map_smul a

/-- A deck transformation has a matrix in a group without `-1` that uniformises. -/
theorem IsVectorModel.exists_mem_matrix (hm : IsVectorModel T j u Φ x)
    (hΓ : IsUniformization Γ (π ∘ Φ.symm)) (a : G) :
    ∃ M ∈ Γ, (∀ e, Φ (a • e) = M • Φ e) ∧
      ∀ c, mobVec M (u c) = u (a • c) ∨ mobVec M (u c) = -u (a • c) := by
  obtain ⟨N, hN⟩ := hm.exists_matrix a
  have hPN : ∀ z, (π ∘ Φ.symm) (N • z) = (π ∘ Φ.symm) z := hm.proj_smul hN
  obtain ⟨M, hM, hMz⟩ := (hΓ.2.2.2 UpperHalfPlane.I (N • UpperHalfPlane.I)).1 (hPN _).symm
  have hall : ∀ z : ℍ, M • z = N • z :=
    congrFun ((isCoveringMap_of_orbits Γ _ hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2).eq_of_comp_eq
      (continuous_const_smul M) (continuous_const_smul N)
      (funext fun z => (hΓ.apply_smul hM z).trans (hPN z).symm) UpperHalfPlane.I hMz)
  refine ⟨M, hM, fun e => by rw [hall]; exact hm.map_smul a N hN e, fun c => ?_⟩
  rcases sl2_eq_one_or_neg_one_of_eventually_fix (N⁻¹ * M) UpperHalfPlane.I
    (Eventually.of_forall fun z => by rw [mul_smul, hall, inv_smul_smul]) with e | e
  · rw [← inv_mul_eq_one.1 e]
    exact hN c
  · rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e
    rw [e, mobVec_neg_matrix]
    rcases hN c with h | h <;> simp [h]

/-- Two matrices of a group without `-1` that uniformises agree when they move one point alike. -/
theorem eq_of_smul_eq_of_neg_one_notMem {P : ℍ → S} (hΓ : IsUniformization Γ P)
    (hneg : (-1 : SL(2, ℝ)) ∉ Γ) {M M' : SL(2, ℝ)} (hM : M ∈ Γ) (hM' : M' ∈ Γ) {z : ℍ}
    (e : M • z = M' • z) : M = M' := by
  have hmem : M'⁻¹ * M ∈ Γ := Γ.mul_mem (Γ.inv_mem hM') hM
  rcases hΓ.eq_one_or_eq_neg_one hmem
    (by rw [mul_smul, e, inv_smul_smul] : (M'⁻¹ * M) • z = z) with e' | e'
  · exact (inv_mul_eq_one.1 e').symm
  · exact absurd (e' ▸ hmem) hneg

/-- A deck transformation that is a shear by one in a coordinate at a cusp generates the
stabiliser of the cusp. -/
theorem IsVectorModel.eq_or_eq_inv_of_stabilizer (hm : IsVectorModel T j u Φ x)
    {c : C} {t a : G} (ht : MulAction.stabilizer G c = Subgroup.zpowers t) (hac : a • c = c)
    {g : SL(2, ℝ)} {q : Puncture j} (hg : IsCuspCoordinate j (π ∘ Φ.symm) q g) {s : ℝ}
    (hs : s ≠ 0) (hgu : mobVec g (s, 0) = u c ∨ mobVec g (s, 0) = -u c)
    (ha : ∀ w : ℍ, Φ (a • Φ.symm (g • w)) = g • trans 1 • w) : a = t ∨ a = t⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, t ^ k = a := by
    have h : a ∈ MulAction.stabilizer G c := hac
    rwa [ht, Subgroup.mem_zpowers_iff] at h
  have htc : t • c = c := by
    rw [← MulAction.mem_stabilizer_iff, ht]
    exact Subgroup.mem_zpowers t
  obtain ⟨N, hN⟩ := hm.exists_matrix t
  -- the matrix of the generator in the coordinate is triangular with equal diagonal
  set K := g⁻¹ * N * g with hK
  have hKv : mobVec K (s, 0) = (s, 0) ∨ mobVec K (s, 0) = -(s, 0) := by
    have h1 : mobVec N (mobVec g (s, 0)) = mobVec g (s, 0) ∨
        mobVec N (mobVec g (s, 0)) = -mobVec g (s, 0) := by
      have h := hN c
      rw [htc] at h
      rcases hgu with e | e <;> rw [e] <;> rcases h with h | h <;> simp [mobVec_neg, h]
    have h0 : mobVec g⁻¹ (mobVec g (s, 0)) = (s, 0) := by
      rw [← mobVec_mul, inv_mul_cancel, mobVec_one]
    rcases h1 with h | h
    · exact Or.inl (by rw [hK, mobVec_mul, mobVec_mul, h, h0])
    · exact Or.inr (by rw [hK, mobVec_mul, mobVec_mul, h, mobVec_neg, h0])
  have h10 : K 1 0 = 0 := by
    rcases hKv with h | h <;> simpa [mobVec, hs] using congrArg Prod.snd h
  have h11 : K 1 1 = K 0 0 := by
    have hdet := sl2_det K
    rw [h10, mul_zero, sub_zero] at hdet
    rcases hKv with h | h
    · have h0 : K 0 0 = 1 := by
        have e : K 0 0 * s = 1 * s := by simpa [mobVec] using congrArg Prod.fst h
        exact mul_right_cancel₀ hs e
      rw [h0] at hdet ⊢
      linarith
    · have h0 : K 0 0 = -1 := by
        have e : K 0 0 * s = -1 * s := by simpa [mobVec] using congrArg Prod.fst h
        exact mul_right_cancel₀ hs e
      rw [h0] at hdet ⊢
      linarith
  set b := K 0 1 / K 0 0
  have hb : ∀ w : ℍ, N • g • w = g • trans b • w := fun w => by
    rw [← smul_eq_trans_of_triangular h10 h11 w, hK, mul_smul, mul_smul, smul_inv_smul]
  have hpow : ∀ (m : ℤ) (e : E), Φ (t ^ m • e) = N ^ m • Φ e := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro e
      rw [zpow_add_one, mul_smul, ih, hm.map_smul t N hN, zpow_add_one, mul_smul]
    | pred m ih =>
      intro e
      rw [zpow_sub_one, mul_smul, ih, zpow_sub_one, mul_smul]
      congr 1
      rw [eq_inv_smul_iff, ← hm.map_smul t N hN, smul_inv_smul]
  have hkb : (k : ℝ) * b = 1 := by
    have h := ha UpperHalfPlane.I
    rw [hpow, Φ.apply_symm_apply, zpow_smul_of_smul hb, trans_zpow] at h
    have e := congrArg UpperHalfPlane.re ((smul_left_cancel_iff g).1 h)
    rw [trans_smul_re, trans_smul_re] at e
    linarith
  -- the translation length is not shorter than one
  rcases le_or_gt |k| 1 with hk | hk
  · rcases (abs_le.1 hk) with ⟨h₁, h₂⟩
    rcases (by omega : k = 1 ∨ k = -1 ∨ k = 0) with rfl | rfl | rfl
    · exact Or.inl (zpow_one t)
    · exact Or.inr (zpow_neg_one t)
    · simp at hkb
  · exfalso
    have hk' : (1 : ℝ) < |(k : ℝ)| := by exact_mod_cast hk
    have hab : |b| * |(k : ℝ)| = 1 := by rw [← abs_mul, mul_comm, hkb, abs_one]
    have hb0 : 0 < |b| := abs_pos.2 fun h => by simp [h] at hkb
    obtain ⟨z, hz⟩ := hg.2.2 |b| ⟨hb0, by nlinarith⟩
    refine hz ?_
    rw [← trans_smul_eq_vadd]
    have hP : ∀ w : ℍ, (π ∘ Φ.symm) (N • w) = (π ∘ Φ.symm) w := hm.proj_smul hN
    rcases abs_choice b with e | e <;> rw [e]
    · rw [← hb, hP]
    · have h' := hb (trans (-b) • z)
      rw [← mul_smul (trans b), ← trans_add, add_neg_cancel, trans_zero, one_smul] at h'
      rw [← h', hP]

/-- **The spin framing.**  The deck group maps onto a group without `-1` uniformising a decorated
point, moving the vectors up to sign; a generator of the stabiliser of a cusp reverses its
vector when the group contains minus a shear at every cusp. -/
theorem IsVectorModel.exists_spinFraming (hm : IsVectorModel T j u Φ x)
    (hΓ : IsUniformization Γ (π ∘ Φ.symm)) (hneg : (-1 : SL(2, ℝ)) ∉ Γ)
    (hsh : ∀ (q : Puncture j) (g : SL(2, ℝ)), IsCuspCoordinate j (π ∘ Φ.symm) q g →
      g * -trans 1 * g⁻¹ ∈ Γ) :
    ∃ N : G →* SL(2, ℝ), (∀ a, N a ∈ Γ) ∧ (∀ M ∈ Γ, ∃ a, N a = M) ∧
      (∀ a e, Φ (a • e) = N a • Φ e) ∧
      (∀ a c, mobVec (N a) (u c) = u (a • c) ∨ mobVec (N a) (u c) = -u (a • c)) ∧
      ∀ c t, MulAction.stabilizer G c = Subgroup.zpowers t → mobVec (N t) (u c) = -u c := by
  choose f hf hfΦ hfu using hm.exists_mem_matrix hΓ
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b =>
    eq_of_smul_eq_of_neg_one_notMem hΓ hneg (hf _) (Γ.mul_mem (hf a) (hf b))
      (z := Φ (Φ.symm UpperHalfPlane.I)) (by rw [mul_smul, ← hfΦ, ← hfΦ, ← hfΦ, mul_smul])
  let N : G →* SL(2, ℝ) := MonoidHom.mk' f hmul
  have honto : ∀ M ∈ Γ, ∃ a, f a = M := by
    intro M hM
    set e₀ := Φ.symm UpperHalfPlane.I
    obtain ⟨a, ha⟩ := T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
      (hΓ.apply_smul hM UpperHalfPlane.I)
    refine ⟨a, eq_of_smul_eq_of_neg_one_notMem hΓ hneg (hf a) hM (z := Φ e₀) ?_⟩
    simp only at ha
    rw [← hfΦ, ha, Φ.apply_symm_apply, Φ.apply_symm_apply]
  refine ⟨N, hf, honto, hfΦ, hfu, fun c t ht => ?_⟩
  obtain ⟨q, g, s, -, hs, hgu, hg, -⟩ := hm.exists_coordinate c
  obtain ⟨a, ha⟩ := honto _ (hsh q g hg)
  set M := g * -trans 1 * g⁻¹ with hMdef
  have hMu : mobVec M (u c) = -u c := by
    have h1 : mobVec M (mobVec g (s, 0)) = -mobVec g (s, 0) := by
      rw [hMdef, ← mobVec_mul, inv_mul_cancel_right, mobVec_mul, mobVec_neg_matrix, ← mobVec_neg]
      simp [mobVec, trans_apply]
    rcases hgu with e | e <;> rw [e] at h1
    · exact h1
    · rw [mobVec_neg] at h1
      exact neg_inj.1 h1
  have hac : a • c = c := by
    refine hm.smul_eq_of_vector ?_
    have h := hfu a c
    rw [ha, hMu] at h
    rcases h with h | h
    · exact Or.inr h.symm
    · exact Or.inl (neg_inj.1 h).symm
  have haw : ∀ w : ℍ, Φ (a • Φ.symm (g • w)) = g • trans 1 • w := fun w => by
    rw [hfΦ, Φ.apply_symm_apply, ha, hMdef, mul_smul, inv_smul_smul, mul_smul, neg_smul_eq]
  rcases hm.eq_or_eq_inv_of_stabilizer ht hac hg hs.ne' hgu haw with rfl | rfl
  · exact (congrArg (mobVec · (u c)) ha).trans hMu
  · have e : N t = M⁻¹ := by rw [← ha, ← inv_inv (N t), ← map_inv]; rfl
    rw [e]
    have h2 := congrArg (mobVec M⁻¹) hMu
    rw [← mobVec_mul, inv_mul_cancel, mobVec_one, mobVec_neg] at h2
    exact neg_eq_iff_eq_neg.1 h2.symm

/-- **The signs of the spin framing** on the vectors of the cusps. -/
theorem IsVectorModel.exists_baseSign (hm : IsVectorModel T j u Φ x)
    (hΓ : IsUniformization Γ (π ∘ Φ.symm)) (hneg : (-1 : SL(2, ℝ)) ∉ Γ)
    (hsh : ∀ (q : Puncture j) (g : SL(2, ℝ)), IsCuspCoordinate j (π ∘ Φ.symm) q g →
      g * -trans 1 * g⁻¹ ∈ Γ) :
    ∃ (N : G →* SL(2, ℝ)) (ε : G → C → ℝ), (∀ a, N a ∈ Γ) ∧
      (∀ a c, ε a c = 1 ∨ ε a c = -1) ∧
      (∀ a c, mobVec (N a) (u c) = ε a c • u (a • c)) ∧
      ∀ c t, MulAction.stabilizer G c = Subgroup.zpowers t → ε t c = -1 := by
  classical
  obtain ⟨N, hmem, -, -, hN, hcusp⟩ := hm.exists_spinFraming hΓ hneg hsh
  refine ⟨N, fun a c => if mobVec (N a) (u c) = -u (a • c) then -1 else 1, hmem,
    fun a c => by dsimp only; split_ifs <;> simp, fun a c => ?_, fun c t ht => if_pos ?_⟩
  · dsimp only
    split_ifs with h
    · simp [h]
    · simp [(hN a c).resolve_right h]
  · have htc : t • c = c := by
      rw [← MulAction.mem_stabilizer_iff, ht]
      exact Subgroup.mem_zpowers t
    rw [htc]
    exact hcusp c t ht

end Teichmuller
