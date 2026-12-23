/-
Free homotopy in a Seifert fibred manifold seen on the base less some centres.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.CurvePairs.Basic
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedEnds
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedSetup
import Canon.Manifold3.SeifertInvariants.Proofs.BaseBasis
import Canon.Manifold3.SeifertInvariants.Proofs.DiscPart

/-!
# Annuli told apart on the base less cone points

A homomorphism of the group of the base less the centres of some tubes, in which the small circle
round each centre dies with the power of the multiplicity, is defined on the group of the
manifold.  So it takes conjugate values on the images of freely homotopic loops.

## Main definitions

* `Manifold3.SeifertIsotopy.centreCircle`: the small circle round a centre.

## Main results

* `Manifold3.SeifertIsotopy.isConj_of_homotopic_over`: the values are conjugate.
* `Manifold3.SeifertIsotopy.isUnmatchedPair_of_detection`: annuli told apart by such values.
-/

open Set Function Topology Metric FundamentalGroup
open NormalSurfaces.SeifertClass (centresCompl centresMap)
open Canon.AxisPunctures (complement base lasso)
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The circle of radius an eighth round the centre `k`. -/
def centreCircle {n : ℕ} (k : Fin n) : C(Circle, complement n) :=
  ⟨fun u => ⟨((k : ℕ) : ℂ) + (1 / 8 : ℂ) * u,
    NormalSurfaces.SeifertClass.mem_complement_of_dist_lt k (by simp) (by simp [Circle.norm_coe]; norm_num)⟩,
    by fun_prop⟩

/-- The circle round a centre represents a conjugate of the lasso. -/
theorem exists_representsLoop_centreCircle {n : ℕ} (k : Fin n) :
    ∃ g, RepresentsLoop (g * lasso n k * g⁻¹) (centreCircle k) := by
  obtain ⟨g, hg⟩ := NormalSurfaces.SeifertClass.exists_conj_lasso_zpow k
    ⟨fun u : Circle => (1 / 8 : ℂ) * u, by fun_prop⟩ (fun u => by simp) (fun u => by simp [Circle.norm_coe]; norm_num)
    (d := 1) (by
      refine Eq.trans (congrArg Circle.degree (ContinuousMap.ext fun u => Circle.ext ?_))
        Circle.degree_id
      show (Jordan.dir ((1 / 8 : ℂ) * u) : ℂ) = u
      rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num,
        Jordan.dir_ofReal_mul (by norm_num)])
    (centreCircle k) fun u => rfl
  exact ⟨g, by simpa using hg⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : SeifertFibration M} {r : ℕ} {V : Fin (r + 1) → S.FibredTube}
  {J : ℂ → Quotient S.fibres} [T2Space (Quotient S.fibres)]

/-- **Detection.** Homomorphisms in which the circles round the centres have the orders of the
tubes take conjugate values below freely homotopic loops. -/
theorem isConj_of_homotopic_over
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    (hJ : IsOpenEmbedding J) (hJV : ∀ k : Fin (r + 1), J ((k : ℕ) : ℂ) = S.fibreMk (V k).centre)
    (hconn : IsConnected (centresCompl J r)) {H : Type*} [Group H] {y₀ : ↥(centresCompl J r)}
    (θ : FundamentalGroup ↥(centresCompl J r) y₀ →* H)
    (hθ : ∀ k, ∃ g, θ g ^ (V k).α = 1 ∧
      RepresentsLoop g ((centresMap hJ.continuous hJ.injective r).comp (centreCircle k)))
    {a b : C(Circle, M)} (hab : a.Homotopic b) {γ δ : C(Circle, ↥(centresCompl J r))}
    (ha : ∀ z, S.fibreMk (a z) = γ z) (hb : ∀ z, S.fibreMk (b z) = δ z)
    {g h : FundamentalGroup ↥(centresCompl J r) y₀} (hg : RepresentsLoop g γ)
    (hh : RepresentsLoop h δ) : IsConj (θ g) (θ h) := by
  have hop : IsOpen (centresCompl J r) := (finite_range _).isClosed.isOpen_compl
  have : PathConnectedSpace ↥(centresCompl J r) := by
    have : LocallyPathConnectedSpace (Quotient S.fibres) :=
      have : LocallyPathConnectedSpace M :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
      (IsOpenQuotientMap.mk S.fibreMk_surjective S.continuous_fibreMk
        S.isOpenMap_fibreMk).isQuotientMap.locallyPathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.1 (hop.isConnected_iff_isPathConnected.1 hconn)
  set U : Set M := S.fibreMk ⁻¹' centresCompl J r with hUdef
  have hU : U = (⋃ l, (V l).core)ᶜ := by
    ext x
    simp [hUdef, (V _).mem_core_iff, hJV, eq_comm]
  have : PathConnectedSpace U := NormalSurfaces.SeifertClass.pathConnectedSpace_preimage hop hconn
  obtain ⟨x, hx⟩ := S.fibreMk_surjective y₀.1
  let x₀ : U := ⟨x, show S.fibreMk x ∈ centresCompl J r by rw [hx]; exact y₀.2⟩
  let π : C(U, ↥(centresCompl J r)) := ⟨fun x => ⟨S.fibreMk x, x.2⟩,
    (S.continuous_fibreMk.comp continuous_subtype_val).subtype_mk _⟩
  have hπ : π x₀ = y₀ := Subtype.ext hx
  have hmem : ∀ k (a : closedBall (0 : ℂ) 1 × Circle), (a.1 : ℂ) ≠ 0 → (V k).toFun a ∈ U :=
    fun k a h0 => hU ▸ NormalSurfaces.SeifertClass.toFun_mem_compl_iUnion_core hV k h0
  have hA := fun k => NormalSurfaces.SeifertClass.boundaryPoint_mem (V k) (hmem k)
  obtain ⟨-, hext⟩ := NormalSurfaces.SeifertClass.surjective_and_exists_monoidHom_of_tubes hV hU
    (x₀ := x₀) hA fun k => PathConnectedSpace.somePath _ _
  obtain ⟨φ, hφ⟩ := hext (θ.comp (mapOfEq π hπ)) fun k => by
    have hto := (V k).isTube_openTube.isOpenEmbedding
    have hoff := NormalSurfaces.SeifertClass.openTube_mem_iff hV hU k
    obtain ⟨j, hj, hj0⟩ := (V k).exists_isTubeChart
    obtain ⟨ε, G, hε, hG0, hGc, hG, hGn⟩ :=
      NormalSurfaces.SeifertClass.exists_chartCoordinate hJ hj.isOpenEmbedding k
        (hj0.trans (hJV k).symm)
    obtain ⟨μ, g₁, hμ, hg₁⟩ := NormalSurfaces.SeifertClass.exists_conj_lasso_rim hε hGc k hG0
      (fun v hv => (hG v hv).2) hGn rfl
    obtain ⟨g₂, hg₂, hg₂'⟩ := hθ k
    obtain ⟨g₃, hg₃⟩ := exists_representsLoop_centreCircle k
    let cm := centresMap hJ.continuous hJ.injective r
    let p : Path (cm (base (r + 1))) y₀ := PathConnectedSpace.somePath _ _
    let T := (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map cm (base (r + 1)))
    have hT : ∀ {w : FundamentalGroup (complement (r + 1)) (base (r + 1))}
        {ν : C(Circle, complement (r + 1))}, RepresentsLoop w ν →
          RepresentsLoop (T w) (cm.comp ν) :=
      fun hw => (representsLoop_mulEquivOfPath_iff p).2 (hw.map cm)
    have hl : θ (T (lasso (r + 1) k)) ^ (V k).α = 1 := by
      obtain ⟨c, hc⟩ := isConj_iff.1 (θ.map_isConj ((hT hg₃).isConj hg₂'))
      rw [map_mul, map_mul, map_inv] at hc
      rw [← hc, map_mul, map_mul, map_inv] at hg₂
      rw [conj_pow, conj_pow] at hg₂
      simpa using hg₂
    have hv : RepresentsLoop (T (g₁ * lasso (r + 1) k ^
        Circle.winding (fun v => Jordan.dir (G v - G 0)) 0 ε * g₁⁻¹) ^ ((V k).α : ℤ))
        (π.comp (meridianIn hto.continuous hoff)) := by
      refine (representsLoop_zpow (hT hg₁) _).of_homotopic ?_
      have hoff0 : ∀ v : ℂ, v ≠ 0 → j v ∈ centresCompl J r := fun v h0 => by
        obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq v (V k).α_pos
        have hw0 : w ≠ 0 := fun h => h0 (by rw [← hw, h, zero_pow (V k).α_pos.ne'])
        have := (hoff (w, 1)).2 hw0
        rwa [hUdef, mem_preimage, ← hj.fibreMk_eq,
          show tubeProj (V k).p (V k).α (w, 1) = v by simp [tubeProj, hw]] at this
      let K : C(unitInterval × Circle, ↥(centresCompl J r)) :=
        ⟨fun q => ⟨j ((((1 - (q.1 : ℝ)) * ε + q.1) : ℝ) * (q.2 : ℂ) ^ (V k).α),
          hoff0 _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (by
            rcases eq_or_lt_of_le q.1.2.1 with h | h
            · rw [← h]; simpa using hε.ne'
            · nlinarith [q.1.2.2])) (pow_ne_zero _ (Circle.coe_ne_zero _)))⟩,
          (hj.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
      refine ⟨{ toContinuousMap := K, map_zero_left := fun z => Subtype.ext ?_,
                map_one_left := fun z => Subtype.ext ?_ }⟩
      · show j (((1 - (0 : ℝ)) * ε + 0 : ℝ) * (z : ℂ) ^ (V k).α) = J (μ (z ^ ((V k).α : ℤ)))
        have he : ((ε : ℂ) * ((z ^ ((V k).α : ℤ) : Circle) : ℂ)) ∈ closedBall (0 : ℂ) ε := by
          rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hε.le]
        rw [hμ, zero_add, (hG _ he).1]
        simp
      · show j (((1 - (1 : ℝ)) * ε + 1 : ℝ) * (z : ℂ) ^ (V k).α) =
          S.fibreMk ((V k).openTube ((z : ℂ), 1))
        rw [← hj.fibreMk_eq]
        simp [tubeProj]
    have hmer := (representsLoop_mulEquivOfPath_iff
      (PathConnectedSpace.somePath _ x₀)).2 (NormalSurfaces.SeifertClass.representsLoop_meridianIn
        (V k) (hmem k) hto.continuous hoff (1, 1))
    obtain ⟨c, hc⟩ := isConj_iff.1 (hv.isConj (hmer.map_of_eq π hπ))
    show θ (mapOfEq π hπ _) = 1
    have hl' : ∀ d : ℤ, (θ (T (lasso (r + 1) k)) ^ d) ^ (V k).α = 1 := fun d => by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hl, one_zpow]
    rw [← hc]
    simp only [zpow_natCast, map_mul, map_inv, map_pow, map_zpow, conj_pow, hl', mul_one,
      mul_inv_cancel]
  let a' : C(Circle, U) := ⟨fun z => ⟨a z, show S.fibreMk (a z) ∈ _ by rw [ha]; exact (γ z).2⟩, by fun_prop⟩
  let b' : C(Circle, U) := ⟨fun z => ⟨b z, show S.fibreMk (b z) ∈ _ by rw [hb]; exact (δ z).2⟩, by fun_prop⟩
  obtain ⟨ya, hya⟩ := exists_representsLoop x₀ a'
  obtain ⟨yb, hyb⟩ := exists_representsLoop x₀ b'
  let val : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hab' : (val.comp a').Homotopic (val.comp b') := hab
  have key : IsConj (θ (mapOfEq π hπ ya)) (θ (mapOfEq π hπ yb)) := by
    have h := φ.map_isConj (((hya.map val).of_homotopic hab').isConj (hyb.map val))
    rwa [hφ, hφ] at h
  have hga : RepresentsLoop (mapOfEq π hπ ya) γ := by
    have := hya.map_of_eq π hπ
    rwa [show π.comp a' = γ from ContinuousMap.ext fun z => Subtype.ext (ha z)] at this
  have hgb : RepresentsLoop (mapOfEq π hπ yb) δ := by
    have := hyb.map_of_eq π hπ
    rwa [show π.comp b' = δ from ContinuousMap.ext fun z => Subtype.ext (hb z)] at this
  exact ((θ.map_isConj (hg.isConj hga)).trans key).trans (θ.map_isConj (hgb.isConj hh))

/-- Circles of one annulus are freely homotopic. -/
theorem homotopic_annulusLoop {X : Type*} [TopologicalSpace X] (e : C(Circle × ℝ, X)) (v w : ℝ)
    (n : ℤ) : (annulusLoop e v n).Homotopic (annulusLoop e w n) :=
  ⟨{ toFun := fun q => e (q.2 ^ n, (1 - (q.1 : ℝ)) * v + (q.1 : ℝ) * w)
     continuous_toFun := e.continuous.comp
       (((continuous_zpow n).comp continuous_snd).prodMk (by fun_prop))
     map_zero_left := fun z => by simp
     map_one_left := fun z => by simp }⟩

/-- **Annuli told apart by detection.** -/
theorem isUnmatchedPair_of_detection
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    (hJ : IsOpenEmbedding J) (hJV : ∀ k : Fin (r + 1), J ((k : ℕ) : ℂ) = S.fibreMk (V k).centre)
    (hconn : IsConnected (centresCompl J r)) {H : Type*} [Group H] {y₀ : ↥(centresCompl J r)}
    (θ : FundamentalGroup ↥(centresCompl J r) y₀ →* H)
    (hθ : ∀ k, ∃ g, θ g ^ (V k).α = 1 ∧
      RepresentsLoop g ((centresMap hJ.continuous hJ.injective r).comp (centreCircle k)))
    {E₁ E₂ : C(Circle × ℝ, ↥(centresCompl J r))} (hE₁ : IsOpenEmbedding E₁)
    (hE₂ : IsOpenEmbedding E₂) {c₁ c₂ : FundamentalGroup ↥(centresCompl J r) y₀}
    (hc₁ : RepresentsLoop c₁ (annulusLoop E₁ 0 1)) (hc₂ : RepresentsLoop c₂ (annulusLoop E₂ 0 1))
    (hsep : ∀ n m : ℤ, IsConj (θ c₁ ^ n) (θ c₂ ^ m) → n = 0 ∧ m = 0) :
    IsUnmatchedPair S ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(centresCompl J r), Quotient S.fibres)).comp E₁)
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(centresCompl J r), Quotient S.fibres)).comp E₂) := by
  have hop : IsOpen (centresCompl J r) := (finite_range _).isClosed.isOpen_compl
  refine ⟨hop.isOpenEmbedding_subtypeVal.comp hE₁, hop.isOpenEmbedding_subtypeVal.comp hE₂,
    fun v w n m a b hab ha hb => hsep n m ?_⟩
  have key : ∀ (E : C(Circle × ℝ, ↥(centresCompl J r))) (v : ℝ) (n : ℤ) {c},
      RepresentsLoop c (annulusLoop E 0 1) →
        RepresentsLoop (c ^ n : FundamentalGroup ↥(centresCompl J r) y₀) (annulusLoop E v n) := by
    intro E v n c hc
    refine (representsLoop_zpow hc n).of_homotopic ?_
    rw [show (annulusLoop E 0 1).comp ⟨fun u : Circle => u ^ n, continuous_zpow n⟩ =
      annulusLoop E 0 n from ContinuousMap.ext fun z => by simp]
    exact homotopic_annulusLoop E 0 v n
  have h := isConj_of_homotopic_over hV hJ hJV hconn θ hθ hab (γ := annulusLoop E₁ v n)
    (δ := annulusLoop E₂ w m) ha hb (key E₁ v n hc₁) (key E₂ w m hc₂)
  rwa [map_zpow, map_zpow] at h

end Manifold3.SeifertIsotopy

end
