/-
The values of the twisted corner loops in two commutative subgroups.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.CornerClass
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.TwistLetters
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistLetters

/-!
# The values of the twist

A cocycle on a middle level that takes the segments of the strips between top ends of slits into
two commutative subgroups, by the parts of the strips, takes the four such segments beside a strip
of the twisted part, carried by the twist, to the entries of a table of the twist, up to one
conjugation.

## Main results

* `Manifold3.SeifertBlocks.exists_twist_values`
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open VanKampen FundamentalGroup

/-- An induced homomorphism followed by the homomorphism of a cocycle is that of the cocycle read
through the map. -/
theorem IsInducedHom.exists_value {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group H] {Q : Quarters X} {T : Quarters Y} {f : C(X, Y)}
    {φ : FundamentalGroup X (Q.corner 0) →* FundamentalGroup Y (T.corner 0)}
    (hφ : IsInducedHom f φ) {Ψ : ∀ a b : Y, Path a b → H} (hΨ : IsCocycleOn univ Ψ)
    {ρ : FundamentalGroup Y (T.corner 0) →* H} {z : H}
    (hρ : ∀ p : Path (T.corner 0) (T.corner 0),
      ρ (T.classOf (T.corner_mem _ _ 0) (T.corner_mem _ _ 0) p) = z * Ψ _ _ p * z⁻¹) :
    ∃ c : H, ∀ p : Path (Q.corner 0) (Q.corner 0),
      ρ (φ (Q.classOf (Q.corner_mem _ _ 0) (Q.corner_mem _ _ 0) p)) =
        c * Ψ _ _ (p.map f.continuous) * c⁻¹ := by
  obtain ⟨P, hP⟩ := hφ
  refine ⟨z * (Ψ _ _ P)⁻¹, fun p => ?_⟩
  have key : φ (Q.classOf (Q.corner_mem _ _ 0) (Q.corner_mem _ _ 0) p) =
      T.classOf (T.corner_mem _ _ 0) (T.corner_mem _ _ 0)
        (P.symm.trans ((p.map f.continuous).trans P)) := by
    rw [hP, Q.classOf_self, T.classOf_self, fundamentalGroupMulEquivOfPath_apply]
    show Path.Homotopic.Quotient.trans _ (Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.mk (p.symm.map f.continuous)) _) =
        Path.Homotopic.Quotient.mk _
    rw [Path.trans_symm, Path.trans_symm, Path.symm_symm, ← Path.map_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  rw [key, hρ, hΨ.1 _ _ (fun _ => mem_univ _) (fun _ => mem_univ _),
    hΨ.1 _ _ (fun _ => mem_univ _) (fun _ => mem_univ _), hΨ.value_symm]
  group

variable {G G' H : Type*} [Group G] [Group G'] [Group H] (φ : G →* G') (ρ : G' →* H)
  {Q₁ Q₂ : Subgroup H} (hQ₁ : ∀ x ∈ Q₁, ∀ y ∈ Q₁, Commute x y)
  (hQ₂ : ∀ x ∈ Q₂, ∀ y ∈ Q₂, Commute x y) {U V S N : G} {U' V' S' N' K : G'}
  (ha₁ : ρ U'⁻¹ ∈ Q₁) (hb₁ : ρ (U' * N' * U'⁻¹) ∈ Q₁) (ha₂ : ρ V'⁻¹ ∈ Q₂)
  (hb₂ : ρ (U' * N'⁻¹ * U'⁻¹ * S') ∈ Q₂)

include hQ₁ ha₁ hb₁ ha₂ hb₂ in
/-- The letters under a homomorphism into two commutative subgroups. -/
theorem exists_letter_values :
    ∃ a₁ b₁ a₂ b₂ : H, a₁ ∈ Q₁ ∧ b₁ ∈ Q₁ ∧ a₂ ∈ Q₂ ∧ b₂ ∈ Q₂ ∧ ρ U' = a₁⁻¹ ∧ ρ V' = a₂⁻¹ ∧
      ρ N' = b₁ ∧ ρ S' = b₁ * b₂ := by
  have hN : ρ (U' * N' * U'⁻¹) = ρ N' := by
    have hc : ρ U'⁻¹ * ρ (U' * N' * U'⁻¹) = ρ (U' * N' * U'⁻¹) * ρ U'⁻¹ := hQ₁ _ ha₁ _ hb₁
    calc ρ (U' * N' * U'⁻¹) = ρ (U' * N' * U'⁻¹) * ρ U'⁻¹ * (ρ U'⁻¹)⁻¹ := by group
      _ = ρ U'⁻¹ * ρ (U' * N' * U'⁻¹) * (ρ U'⁻¹)⁻¹ := by rw [hc]
      _ = ρ N' := by simp only [map_mul, map_inv]; group
  refine ⟨_, _, _, _, ha₁, hN ▸ hb₁, ha₂, hb₂, by simp, by simp, rfl, ?_⟩
  rw [show U' * N'⁻¹ * U'⁻¹ * S' = (U' * N' * U'⁻¹)⁻¹ * S' by group, map_mul, map_inv, hN]
  group

include hQ₁ hQ₂ ha₁ hb₁ ha₂ hb₂

/-- **The table of the twist of the first part.** -/
theorem exists_twistTable_one
    (hU : φ U = K * (V' * U'⁻¹ * S' * V' * S'⁻¹) * K⁻¹) (hV : φ V = K * V' * K⁻¹)
    (hS : φ S = K * (S' * V'⁻¹) * K⁻¹)
    (hN : φ N = K * (N' * V'⁻¹ * U' * N'⁻¹ * N'⁻¹) * K⁻¹) :
    ∃ (T : TwistTable Q₁ Q₂) (c : H), Commute T.w T.rho ∧
      c * ρ (φ (U * N * U⁻¹)) * c⁻¹ = T.C ∧
      c * ρ (φ (U * (U * N * U⁻¹))) * c⁻¹ = T.K⁻¹ * T.w⁻¹ * T.e ∧
      c * ρ (φ (U * N⁻¹ * U⁻¹ * S)) * c⁻¹ = T.e⁻¹ * T.rho ∧
      c * ρ (φ V⁻¹) * c⁻¹ = T.w := by
  obtain ⟨a₁, b₁, a₂, b₂, ha, hb, ha', hb', eU, eV, eN, eS⟩ :=
    exists_letter_values ρ hQ₁ ha₁ hb₁ ha₂ hb₂
  have hc : a₁ * b₁ = b₁ * a₁ := hQ₁ _ ha _ hb
  have hc' : b₂ * a₂ = a₂ * b₂ := hQ₂ _ hb' _ ha'
  set k := ρ K with hk
  have vU : ρ (φ U) = k * (a₂⁻¹ * a₁ * b₁ * a₂⁻¹ * b₁⁻¹) * k⁻¹ := by
    calc ρ (φ U) = k * (a₂⁻¹ * a₁ * b₁ * (b₂ * a₂⁻¹) * b₂⁻¹ * b₁⁻¹) * k⁻¹ := by
          simp only [hU, map_mul, map_inv, eU, eV, eS, inv_inv, hk]; simp [mul_assoc]
      _ = _ := by
          rw [show b₂ * a₂⁻¹ = a₂⁻¹ * b₂ from
            (Commute.inv_right (show Commute b₂ a₂ from hc')).eq]
          simp [mul_assoc]
  have vN : ρ (φ N) = k * (b₁ * a₂ * a₁⁻¹ * b₁⁻¹ * b₁⁻¹) * k⁻¹ := by
    simp only [hN, map_mul, map_inv, eU, eV, eN, inv_inv, hk]
  have vS : ρ (φ S) = k * (b₁ * b₂ * a₂) * k⁻¹ := by
    simp only [hS, map_mul, map_inv, eV, eS, inv_inv, hk]
  have vD : ρ (φ (U * N * U⁻¹)) = k * (b₁⁻¹ * a₁⁻¹ * a₂) * k⁻¹ := by
    calc ρ (φ (U * N * U⁻¹))
        = k * (a₂⁻¹ * (a₁ * b₁) * (a₁⁻¹ * b₁⁻¹) * a₂ * b₁⁻¹ * a₁⁻¹ * a₂) * k⁻¹ := by
          simp only [map_mul, map_inv, vU, vN]; simp [mul_assoc]
      _ = _ := by rw [hc]; simp [mul_assoc]
  refine ⟨⟨a₂, b₁⁻¹ * a₁⁻¹, b₁⁻¹ * b₁⁻¹ * a₁⁻¹, b₂, ha', hb',
    mul_mem (inv_mem hb) (inv_mem ha),
    mul_mem (mul_mem (inv_mem hb) (inv_mem hb)) (inv_mem ha)⟩, a₂ * k⁻¹, hQ₂ _ ha' _ hb', ?_, ?_,
    ?_, ?_⟩
  · rw [vD, TwistTable.C]; simp [mul_assoc]
  · rw [map_mul φ U, map_mul ρ (φ U), vU, vD]; simp [mul_assoc]
  · rw [show U * N⁻¹ * U⁻¹ * S = (U * N * U⁻¹)⁻¹ * S by simp [mul_assoc], map_mul φ,
      map_mul ρ, map_inv,
      map_inv, vD, vS]
    simp [mul_assoc]
  · simp only [hV, map_mul, map_inv, eV, hk]; simp [mul_assoc]

/-- **The table of the twist of the second part.** -/
theorem exists_twistTable_two (hU : φ U = K * U' * K⁻¹)
    (hV : φ V = K * (S'⁻¹ * U' * S' * V'⁻¹ * U') * K⁻¹) (hS : φ S = K * (U'⁻¹ * S') * K⁻¹)
    (hN : φ N = K * (U'⁻¹ * S' * N'⁻¹ * S' * V'⁻¹ * U') * K⁻¹) :
    ∃ (T : TwistTable Q₂ Q₁) (c : H), Commute T.w T.rho ∧
      c * ρ (φ (U * N⁻¹ * U⁻¹ * S)) * c⁻¹ = T.C ∧
      c * ρ (φ (U * N⁻¹ * U⁻¹ * S * V)) * c⁻¹ = T.K⁻¹ * T.w⁻¹ * T.e ∧
      c * ρ (φ (U * N * U⁻¹)) * c⁻¹ = T.e⁻¹ * T.rho ∧
      c * ρ (φ (U * N⁻¹ * U⁻¹ * U⁻¹ * (U * N * U⁻¹))) * c⁻¹ = T.w := by
  obtain ⟨a₁, b₁, a₂, b₂, ha, hb, ha', hb', eU, eV, eN, eS⟩ :=
    exists_letter_values ρ hQ₁ ha₁ hb₁ ha₂ hb₂
  have hc : a₁ * b₁ = b₁ * a₁ := hQ₁ _ ha _ hb
  have hc' : b₂ * a₂ = a₂ * b₂ := hQ₂ _ hb' _ ha'
  set k := ρ K with hk
  have vU : ρ (φ U) = k * a₁⁻¹ * k⁻¹ := by
    simp only [hU, map_mul, map_inv, eU, hk]
  have vV : ρ (φ V) = k * (b₂⁻¹ * a₁⁻¹ * b₂ * a₂ * a₁⁻¹) * k⁻¹ := by
    calc ρ (φ V) = k * (b₂⁻¹ * (b₁⁻¹ * (a₁⁻¹ * b₁)) * b₂ * a₂ * a₁⁻¹) * k⁻¹ := by
          simp only [hV, map_mul, map_inv, eU, eV, eS, inv_inv, hk]; simp [mul_assoc]
      _ = _ := by
          rw [(Commute.inv_left (show Commute a₁ b₁ from hc)).eq]
          simp [mul_assoc]
  have vN : ρ (φ N) = k * (a₁ * b₁ * b₂ * b₂ * a₂ * a₁⁻¹) * k⁻¹ := by
    simp only [hN, map_mul, map_inv, eU, eV, eN, eS, inv_inv, hk]; simp [mul_assoc]
  have vS : ρ (φ S) = k * (a₁ * b₁ * b₂) * k⁻¹ := by
    simp only [hS, map_mul, map_inv, eU, eS, inv_inv, hk]; simp [mul_assoc]
  have vD : ρ (φ (U * N * U⁻¹)) = k * (b₁ * b₂ * b₂ * a₂) * k⁻¹ := by
    simp [vU, vN, mul_assoc]
  have vC : ρ (φ (U * N⁻¹ * U⁻¹ * S)) = k * (a₂⁻¹ * b₂⁻¹ * b₂⁻¹ * a₁ * b₂) * k⁻¹ := by
    rw [show U * N⁻¹ * U⁻¹ * S = (U * N * U⁻¹)⁻¹ * S by simp [mul_assoc], map_mul φ,
      map_mul ρ, map_inv,
      map_inv, vD, vS]
    calc _ = k * (a₂⁻¹ * b₂⁻¹ * b₂⁻¹ * (b₁⁻¹ * (a₁ * b₁)) * b₂) * k⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [hc]; simp [mul_assoc]
  refine ⟨⟨a₁, b₂ * a₂⁻¹ * b₂⁻¹ * b₂⁻¹, a₂⁻¹ * b₂⁻¹ * b₂⁻¹, b₁, ha, hb,
    mul_mem (mul_mem (mul_mem hb' (inv_mem ha')) (inv_mem hb')) (inv_mem hb'),
    mul_mem (mul_mem (inv_mem ha') (inv_mem hb')) (inv_mem hb')⟩,
    (a₂⁻¹ * b₂⁻¹ * b₂⁻¹)⁻¹ * k⁻¹, hQ₁ _ ha _ hb,
    ?_, ?_, ?_, ?_⟩
  · rw [vC, TwistTable.C]; simp [mul_assoc]
  · rw [map_mul φ, map_mul ρ, vC, vV]
    calc _ = b₂ * a₂ * a₁⁻¹ * (a₂⁻¹ * b₂⁻¹ * b₂⁻¹) := by simp [mul_assoc]
      _ = b₂ * (b₂ * a₂) * b₂⁻¹ * a₁⁻¹ * (a₂⁻¹ * b₂⁻¹ * b₂⁻¹) := by
          rw [hc']
          simp [← mul_assoc, hc']
      _ = _ := by simp [mul_assoc]
  · rw [vD]; simp [mul_assoc]
  · rw [show U * N⁻¹ * U⁻¹ * U⁻¹ * (U * N * U⁻¹) =
        (U * N * U⁻¹)⁻¹ * U⁻¹ * (U * N * U⁻¹) by
      simp [mul_assoc]]
    rw [map_mul φ, map_mul φ, map_mul ρ, map_mul ρ, map_inv φ, map_inv φ, map_inv ρ, map_inv ρ,
      vD, vU]
    calc _ = b₁⁻¹ * (a₁ * b₁) := by simp [mul_assoc]
      _ = _ := by rw [hc]; simp

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup SeifertIsotopy.Quarters VanKampen

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
  (hg : IsSaddleProfile (Sweep.profile ε)) {H : Type*} [Group H]

omit [T2Space M] in
/-- The value of a segment between the top ends of slits, read in turned blocks, has its heights
lowered by the rise. -/
theorem stripValue_resected {α' a' : Fin 3 → ℤ} (B' : SeifertBlocks o α' β a' b) {t : Fin 3 → ℤ}
    (hB' : ∀ ψ, ∀ z ∈ domain, B'.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap t z), z))
    (j : C(↥(B.height ε ⁻¹' {midValue}), ↥(B'.height ε ⁻¹' {midValue})))
    (hj : ∀ x, (j x : M) = x) {Ψ : ∀ x y : ↥(B'.height ε ⁻¹' {midValue}), Path x y → H}
    (hΨ : IsCocycleOn univ Ψ) {k m m' : ℤ} (hm : m = k ∨ m = k + 1) (hm' : m' = k ∨ m' = k + 1)
    (n n' : ℤ) :
    B.stripValue hε hε' hg (fun _ _ p => Ψ _ _ (p.map j.continuous)) k
        ((m : ℝ) / 2, (n : ℝ) - 1 / 4) ((m' : ℝ) / 2, (n' : ℝ) - 1 / 4) =
      B'.stripValue hε hε' hg Ψ k ((m : ℝ) / 2, ((n - BandCoord.turnRise t m : ℤ) : ℝ) - 1 / 4)
        ((m' : ℝ) / 2, ((n' - BandCoord.turnRise t m' : ℤ) : ℝ) - 1 / 4) := by
  obtain ⟨G, hG, hside⟩ := B.exists_stripMap_resected B' hε hε' hg hB' j hj k
  have hGp : ∀ {m : ℤ}, (m = k ∨ m = k + 1) → ∀ n : ℤ, G ((m : ℝ) / 2, (n : ℝ) - 1 / 4) =
      ((m : ℝ) / 2, ((n - BandCoord.turnRise t m : ℤ) : ℝ) - 1 / 4) := fun {m} hm n => by
    rw [hside _ ?_ ?_, BandCoord.rise_add_rise_side]
    · push_cast; ring_nf
    · rcases hm with rfl | rfl <;> push_cast <;> constructor <;> linarith
    · rw [show 2 * π * ((m : ℝ) / 2) = m * π by ring, Real.sin_int_mul_pi, zero_mul]
  simp only [stripValue]
  rw [← hΨ.map_eq (B'.stripMap hε hε' hg k) (fun _ => mem_univ _)
    (((Path.segment ((m : ℝ) / 2, (n : ℝ) - 1 / 4) ((m' : ℝ) / 2, (n' : ℝ) - 1 / 4)).map
      G.continuous).cast (hGp hm n).symm (hGp hm' n').symm) _]
  exact VanKampen.congr_of_forall_eq Ψ _ _ fun r => DFunLike.congr_fun hG _

/-- **The values of the twist.** -/
theorem exists_twist_values {q : Fin 3} (hq : q ≠ 0) {d : ℤ} {αm am αn an : Fin 3 → ℤ}
    {Bm : SeifertBlocks o αm β am b} {Bn : SeifertBlocks o αn β an b}
    (hBm : ∀ ψ, ∀ z ∈ domain,
      Bm.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q d) z), z))
    (hBn : ∀ ψ, ∀ z ∈ domain,
      Bn.pants (ψ, z) = B.pants (ψ + Complex.arg (turnMap (Pi.single q (d - 1)) z), z))
    {Qm : Quarters ↥(Bm.height ε ⁻¹' {midValue})} (hQm : Bm.IsLevelQuarters hg Qm)
    {Qn : Quarters ↥(Bn.height ε ⁻¹' {midValue})} (hQn : Bn.IsLevelQuarters hg Qn)
    (hn : Bn.height ε = B.height ε)
    {f : C(↥(Bm.height ε ⁻¹' {midValue}), ↥(Bn.height ε ⁻¹' {midValue}))}
    {φ : FundamentalGroup _ (Qm.corner 0) →* FundamentalGroup _ (Qn.corner 0)}
    (hφ : IsInducedHom f φ) {K : FundamentalGroup _ (Qn.corner 0)}
    (hK₁ : q = 1 → φ Qm.letters.U = K * (Qn.letters.V * Qn.letters.U⁻¹ * Qn.letters.S *
        Qn.letters.V * Qn.letters.S⁻¹) * K⁻¹ ∧ φ Qm.letters.V = K * Qn.letters.V * K⁻¹ ∧
      φ Qm.letters.S = K * (Qn.letters.S * Qn.letters.V⁻¹) * K⁻¹ ∧
      φ Qm.letters.N = K * (Qn.letters.N * Qn.letters.V⁻¹ * Qn.letters.U * Qn.letters.N⁻¹ *
        Qn.letters.N⁻¹) * K⁻¹)
    (hK₂ : q = 2 → φ Qm.letters.U = K * Qn.letters.U * K⁻¹ ∧
      φ Qm.letters.V = K * (Qn.letters.S⁻¹ * Qn.letters.U * Qn.letters.S * Qn.letters.V⁻¹ *
        Qn.letters.U) * K⁻¹ ∧
      φ Qm.letters.S = K * (Qn.letters.U⁻¹ * Qn.letters.S) * K⁻¹ ∧
      φ Qm.letters.N = K * (Qn.letters.U⁻¹ * Qn.letters.S * Qn.letters.N⁻¹ * Qn.letters.S *
        Qn.letters.V⁻¹ * Qn.letters.U) * K⁻¹)
    {jm : C(↥(B.height ε ⁻¹' {midValue}), ↥(Bm.height ε ⁻¹' {midValue}))}
    (hjm : ∀ x, (jm x : M) = x)
    {jn' : C(↥(Bn.height ε ⁻¹' {midValue}), ↥(B.height ε ⁻¹' {midValue}))}
    (hjn' : ∀ x, (jn' x : M) = x)
    {Ψ : ∀ x y : ↥(B.height ε ⁻¹' {midValue}), Path x y → H} (hΨ : IsCocycleOn univ Ψ)
    {Q R : Subgroup H} (hQc : ∀ x ∈ Q, ∀ y ∈ Q, Commute x y)
    (hRc : ∀ x ∈ R, ∀ y ∈ R, Commute x y)
    (hmem : ∀ {j m m' : ℤ}, (m = j ∨ m = j + 1) → (m' = j ∨ m' = j + 1) → ∀ n n' : ℤ,
      B.stripValue hε hε' hg Ψ j ((m : ℝ) / 2, (n : ℝ) - 1 / 4) ((m' : ℝ) / 2, (n' : ℝ) - 1 / 4) ∈
        if stripPart j = q then Q else R)
    {k : ℤ} (hk : stripPart k = q) :
    ∃ (T : TwistTable Q R) (c : H), Commute T.w T.rho ∧
      let val := fun (j m n m' n' : ℤ) => c * B.stripValue hε hε' hg
        (fun _ _ p => Ψ _ _ (p.map (jn'.comp (f.comp jm)).continuous)) j
        ((m : ℝ) / 2, (n : ℝ) - 1 / 4) ((m' : ℝ) / 2, (n' : ℝ) - 1 / 4) * c⁻¹
      val k k 1 (k + 1) (d + 1) = T.C ∧ val k k 1 (k + 1) d = T.K⁻¹ * T.w⁻¹ * T.e ∧
      val (k - 1) (k - 1) 1 k 1 = T.e⁻¹ * T.rho ∧ val (k - 1) k 1 k 2 = T.w := by
  have hΨn := hΨ.pullback jn'
  have hΨm := hΨ.pullback (jn'.comp f)
  obtain ⟨ρn, ⟨zn, hzn⟩, hρn⟩ := Bn.exists_cornerHom hε hε' hg hQn hΨn
  obtain ⟨ρm, ⟨zm, hzm⟩, hρm⟩ := Bm.exists_cornerHom hε hε' hg hQm hΨm
  obtain ⟨c₀, hc₀⟩ := hφ.exists_value hΨn hzn
  obtain ⟨jn, hjn⟩ := B.exists_levelId Bn hn
  set z := zm * c₀⁻¹ with hz
  have hcomp : ∀ w, ρm w = z * ρn (φ w) * z⁻¹ := fun w => by
    obtain ⟨p, rfl⟩ : ∃ p : Path (Qm.corner 0) (Qm.corner 0),
        w = Qm.classOf (Qm.corner_mem _ _ 0) (Qm.corner_mem _ _ 0) p := by
      induction w using Path.Homotopic.Quotient.ind with | mk p =>
      exact ⟨p.symm, by rw [Qm.classOf_self, Path.symm_symm]⟩
    rw [hzm, hc₀, hz, show Ψ _ _ ((p.map f.continuous).map jn'.continuous) =
      Ψ _ _ (p.map (jn'.comp f).continuous) from VanKampen.congr_of_forall_eq Ψ _ _ fun _ => rfl]
    group
  -- the values of the twisted segments
  set Ψ₁ : ∀ x y : ↥(B.height ε ⁻¹' {midValue}), Path x y → H :=
    fun _ _ p => Ψ _ _ (p.map (jn'.comp (f.comp jm)).continuous)
  have hΨ₁ : Ψ₁ = fun x y p => (fun _ _ p => Ψ _ _ (p.map (jn'.comp f).continuous))
      (jm x) (jm y) (p.map jm.continuous) := funext fun x => funext fun y => funext fun p =>
    VanKampen.congr_of_forall_eq Ψ _ _ fun _ => rfl
  have hval : ∀ {j m m' : ℤ}, (m = j ∨ m = j + 1) → (m' = j ∨ m' = j + 1) → ∀ n n' : ℤ,
      B.stripValue hε hε' hg Ψ₁ j ((m : ℝ) / 2, (n : ℝ) - 1 / 4)
          ((m' : ℝ) / 2, (n' : ℝ) - 1 / 4) =
        z * ρn (φ ((if Even m then 1
          else Qm.letters.U * Qm.letters.N⁻¹ * Qm.letters.U⁻¹) *
          Qm.pieceWord j m m' ((n' - BandCoord.turnRise (Pi.single q d) m') -
            (n - BandCoord.turnRise (Pi.single q d) m)) *
          (if Even m' then 1 else Qm.letters.U * Qm.letters.N⁻¹ * Qm.letters.U⁻¹)⁻¹)) * z⁻¹ := by
    intro j m m' hm hm' n n'
    rw [hΨ₁, B.stripValue_resected hε hε' hg Bm hBm jm hjm hΨm hm hm', hρm j m m' _ _ hm hm',
      hcomp]
  have hmemn : ∀ {j m m' : ℤ}, (m = j ∨ m = j + 1) → (m' = j ∨ m' = j + 1) → ∀ n : ℤ,
      ρn ((if Even m then 1 else Qn.letters.U * Qn.letters.N⁻¹ * Qn.letters.U⁻¹) *
        Qn.pieceWord j m m' n *
        (if Even m' then 1 else Qn.letters.U * Qn.letters.N⁻¹ * Qn.letters.U⁻¹)⁻¹) ∈
        if stripPart j = q then Q else R := by
    intro j m m' hm hm' n
    set t : Fin 3 → ℤ := Pi.single q (d - 1)
    have h := hρn j m m' 0 n hm hm'
    rw [sub_zero] at h
    rw [← h]
    have h' := hmem hm hm' (BandCoord.turnRise t m) (n + BandCoord.turnRise t m')
    convert h' using 1
    have e := B.stripValue_resected hε hε' hg Bn hBn jn hjn hΨn hm hm'
      (BandCoord.turnRise t m) (n + BandCoord.turnRise t m')
    rw [sub_self, add_sub_cancel_right, Int.cast_zero] at e
    rw [Int.cast_zero, ← e]
    exact VanKampen.congr_of_forall_eq Ψ _ _ fun r => Subtype.ext (by simp [hjn', hjn])
  -- the four letters in the subgroups
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hQQ⟩ : ∃ Q₁ : Subgroup H, (∀ x ∈ Q₁, ∀ y ∈ Q₁, Commute x y) ∧
      ∃ Q₂ : Subgroup H, (∀ x ∈ Q₂, ∀ y ∈ Q₂, Commute x y) ∧
        (q = 1 → Q₁ = Q ∧ Q₂ = R) ∧ (q = 2 → Q₁ = R ∧ Q₂ = Q) := by
    obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
    · exact ⟨Q, hQc, R, hRc, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩
    · exact ⟨R, hRc, Q, hQc, fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩
  have e5 : Qn.coef false true 5 = Qn.letters.U := rfl
  have e2 : Qn.coef false true 2 = Qn.letters.V := rfl
  have e1 : Qn.coef true false 1 = Qn.letters.S := rfl
  have e5' : Qm.coef false true 5 = Qm.letters.U := rfl
  have e2' : Qm.coef false true 2 = Qm.letters.V := rfl
  have e1' : Qm.coef true false 1 = Qm.letters.S := rfl
  obtain rfl | rfl : q = 1 ∨ q = 2 := by fin_cases q <;> simp at hq ⊢
  all_goals
    have ha₁ := hmemn (j := 0) (m := 0) (m' := 0) (.inl rfl) (.inl rfl) 1
    have hb₁ := hmemn (j := 0) (m := 0) (m' := 1) (.inl rfl) (.inr rfl) 0
    have ha₂ := hmemn (j := 1) (m := 2) (m' := 2) (.inr rfl) (.inr rfl) 1
    have hb₂ := hmemn (j := 1) (m := 1) (m' := 2) (.inl rfl) (.inr rfl) 0
    rw [Qn.pieceWord_of_even Even.zero] at ha₁ hb₁
    rw [Qn.pieceWord_of_odd Int.not_even_one] at ha₂ hb₂
    simp only [e5, e2, e1, if_pos Even.zero, if_pos (show Even (2 : ℤ) from even_two),
      if_neg Int.not_even_one, one_mul, mul_one, inv_one, zpow_zero, zpow_one, mul_inv_rev,
      inv_inv, stripPart, show ((1 : Fin 3) = 2) = False by simp, show ((2 : Fin 3) = 1) = False
        by simp, if_true, if_false, mul_assoc] at ha₁ hb₁ ha₂ hb₂
  · obtain ⟨rfl, rfl⟩ := hQQ.1 rfl
    obtain ⟨hU, hV, hS, hN⟩ := hK₁ rfl
    obtain ⟨T, c, hT, h1, h2, h3, h4⟩ := exists_twistTable_one φ ρn hQ₁ hQ₂
      ha₁ (by simpa only [mul_assoc] using hb₁) ha₂ (by simpa only [mul_assoc] using hb₂)
      hU hV hS hN
    obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l := by
      obtain ⟨l, h⟩ : Even k := by by_contra h; simp [stripPart, h] at hk
      exact ⟨l, by omega⟩
    have he : ¬Even (2 * l - 1) := by simp
    have hr : ∀ j, BandCoord.turnRise (Pi.single (1 : Fin 3) d) j = d * ((j + 1) / 2) := fun j => by
      simp [BandCoord.turnRise]
    refine ⟨T, c * z⁻¹, hT, ?_⟩
    intro val
    simp only [val, hval (Or.inl rfl) (Or.inr rfl),
      hval (Or.inl rfl) (Or.inr (sub_add_cancel _ _).symm),
      hval (Or.inr (sub_add_cancel _ _).symm) (Or.inr (sub_add_cancel _ _).symm), hr,
      show (2 * l + 1) / 2 = l by omega, show (2 * l + 1 + 1) / 2 = l + 1 by omega,
      show (2 * l - 1 + 1) / 2 = l by omega, Qm.pieceWord_of_even (even_two_mul l),
      Qm.pieceWord_of_odd he, if_pos (even_two_mul l), if_neg he,
      if_neg (show ¬Even (2 * l + 1) by simp), e5', e2', e1',
      show d + 1 - d * (l + 1) - (1 - d * l) = 0 by ring,
      show d - d * (l + 1) - (1 - d * l) = -1 by ring, sub_self,
      show (2 : ℤ) - d * l - (1 - d * l) = 1 by ring]
    refine ⟨Eq.trans ?_ h1, Eq.trans ?_ h2, Eq.trans ?_ h3, Eq.trans ?_ h4⟩ <;>
      simp only [map_mul, map_inv, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one,
        inv_one, zpow_zero, zpow_neg_one, zpow_one, inv_mul_cancel_left]
  · obtain ⟨rfl, rfl⟩ := hQQ.2 rfl
    obtain ⟨hU, hV, hS, hN⟩ := hK₂ rfl
    obtain ⟨T, c, hT, h1, h2, h3, h4⟩ := exists_twistTable_two φ ρn hQ₁ hQ₂
      ha₁ (by simpa only [mul_assoc] using hb₁) ha₂ (by simpa only [mul_assoc] using hb₂)
      hU hV hS hN
    obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l + 1 := by
      by_contra h
      have : Even k := by
        rcases Int.even_or_odd k with e | ⟨l, e⟩
        exacts [e, absurd ⟨l, e⟩ h]
      simp [stripPart, this] at hk
    have ho : ¬Even (2 * l + 1) := by simp
    have hr : ∀ j, BandCoord.turnRise (Pi.single (2 : Fin 3) d) j = d * (j / 2) := fun j => by
      simp [BandCoord.turnRise]
    refine ⟨T, c * z⁻¹, hT, ?_⟩
    intro val
    have he : Even (2 * l + 1 - 1) := ⟨l, by ring⟩
    simp only [val, hval (Or.inl rfl) (Or.inr rfl),
      hval (Or.inl rfl) (Or.inr (sub_add_cancel _ _).symm),
      hval (Or.inr (sub_add_cancel _ _).symm) (Or.inr (sub_add_cancel _ _).symm), hr,
      show (2 * l + 1 - 1) / 2 = l by omega, show (2 * l + 1) / 2 = l by omega,
      show (2 * l + 1 + 1) / 2 = l + 1 by omega,
      Qm.pieceWord_of_odd ho, Qm.pieceWord_of_even he, if_pos he,
      if_neg ho, if_pos (show Even (2 * l + 1 + 1) from ⟨l + 1, by ring⟩), e5', e2', e1',
      show d + 1 - d * (l + 1) - (1 - d * l) = 0 by ring,
      show d - d * (l + 1) - (1 - d * l) = -1 by ring, sub_self,
      show (2 : ℤ) - d * l - (1 - d * l) = 1 by ring]
    refine ⟨Eq.trans ?_ h1, Eq.trans ?_ h2, Eq.trans ?_ h3, Eq.trans ?_ h4⟩ <;>
      simp only [map_mul, map_inv, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one,
        inv_one, zpow_zero, zpow_neg_one, zpow_one, inv_mul_cancel_left]

end Manifold3.SeifertBlocks

end
