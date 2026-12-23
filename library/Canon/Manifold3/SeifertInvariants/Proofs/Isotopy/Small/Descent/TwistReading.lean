/-
The cocycle of the part tori under the twist of a part of multiplicity two.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ModelBand
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.TwistValues
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartsHom
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistValue
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwoLevels
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.TwistFrame

/-!
# The twisted cocycle of a frame

In a frame from the model the twist of a part of multiplicity two, followed by the cocycle of the
part tori, has after a gauge the values of a table of the twist on the four segments beside a strip
of that part. The two subgroups are the tori of the parts.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_partLetter_eq`: a path of a part is one letter.
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_twistReading`: the reading of the twist.
-/

open Set Function Topology MarkedSurface
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- A path in a part between points of the dividing disc has for value one letter of the part. -/
theorem exists_partLetter_eq {G : Fin 3 → M → Circle × Circle} {i : Fin 3} {W : M → Circle}
    {R : M → ℝ} (hG : F.IsPartMap i W (G i) R) {Ψ : ∀ a b : L, Path a b → PartsGroup}
    (hval : ∀ {a b : L} (p : Path a b) (v : ℤ × ℤ),
      F.HasPartTurns G i p v → Ψ _ _ p = partLetter i v)
    {a b : L} (p : Path a b) (ha : (a : M) ∈ D') (hb : (b : M) ∈ D')
    (hp : ∀ r, (p r : M) ∈ F.part i) : ∃ v, Ψ _ _ p = partLetter i v := by
  set γ : ℝ → M := fun t => (p (projIcc 0 1 zero_le_one t) : M) with hγ
  have hγc : Continuous γ := by fun_prop
  have hmem : ∀ t, γ t ∈ F.part i ∩ L := fun t => ⟨hp _, (p _).2⟩
  have hend : ∀ {x : L}, (x : M) ∈ D' → (x : M) ∈ F.part i → G i x = 1 := fun hx hx' =>
    (hG.eq_one_iff _ ⟨hx', Subtype.coe_prop _⟩).2 hx
  have e0 : G i (γ 0) = 1 := by
    have h : γ 0 = (a : M) := by simp [hγ]
    rw [h]
    exact hend ha (by simpa using hp 0)
  have e1 : G i (γ 1) = 1 := by
    have h : γ 1 = (b : M) := by simp [hγ]
    rw [h]
    exact hend hb (by simpa using hp 1)
  have hc : Continuous fun t => G i (γ t) := hG.continuousOn.comp_continuous hγc hmem
  obtain ⟨n, θ, hθ, he, hn⟩ := exists_hasWinding (W := fun x => (G i x).1) (γ := γ) zero_le_one
    hc.fst.continuousOn (by rw [e0]; rfl) (by rw [e1]; rfl)
  obtain ⟨n', θ', hθ', he', hn'⟩ := exists_hasWinding (W := fun x => (G i x).2) (γ := γ)
    zero_le_one hc.snd.continuousOn (by rw [e0]; rfl) (by rw [e1]; rfl)
  refine ⟨(n, n'), hval p (n, n') ⟨ha, hb, hp, fun r => θ r, fun r => θ' r,
    hθ.comp_continuous continuous_subtype_val fun r => r.2,
    hθ'.comp_continuous continuous_subtype_val fun r => r.2, hn, hn', fun r => ?_⟩⟩
  have hr : γ (r : ℝ) = p r := by simp [hγ]
  rw [← hr]
  exact Prod.ext (he r r.2) (he' r r.2)

end LevelFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {L A A' D F : Set M}

namespace LevelBlocks

/-- **The reading of the twist.** An isotopy of the sides keeps the bottom circle, and the cocycle
of the part tori after its inverse has, after a gauge, the four values of a table of the twist
beside each strip of the part of multiplicity two. -/
theorem exists_twistReading (X : LevelBlocks o L A A') (hDF : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β) (hΦ : X.IsModelFrame Φ) {q r : Fin 3} (hq : q ≠ 0)
    (hr : r ≠ 0) (hqr : q ≠ r) (hβ : X.β q = 2) {d : ℤ} (hd : X.α q + 2 * d = 1)
    (G : Fin 3 → M → Circle × Circle) (hG : ∀ i, i ≠ 0 → ∃ W R, Φ.IsPartMap i W (G i) R)
    {Ψ₀ : ∀ a b : L, Path a b → PartsGroup} (hΨ₀ : VanKampen.IsCocycleOn univ Ψ₀)
    (hval : ∀ i, i ≠ 0 → ∀ {a b : L} (p : Path a b) (v : ℤ × ℤ),
      Φ.HasPartTurns G i p v → Ψ₀ _ _ p = partLetter i v)
    {k : ℤ} (hk : stripPart k = q) :
    ∃ (g : M ≃ₜ M) (h : C(L, L)) (c : L → PartsGroup) (Q R : Subgroup PartsGroup)
      (T : TwistTable Q R),
      IsSideIsotopy L A A' g ∧ g '' D ∩ L = D ∩ L ∧ (∀ x, g (h x) = x) ∧
      (∀ x ∈ Q, ∃ v, x = partLetter q v) ∧ (∀ x ∈ R, ∃ v, x = partLetter r v) ∧
      Φ.IsTwistReading T k d fun a b p => c a * Ψ₀ _ _ (p.map h.continuous) * (c b)⁻¹ := by
  obtain ⟨e, he, heL, heA, heA', hchart⟩ := hΦ
  have hε := X.isSweep.pos
  obtain ⟨hε', hgP⟩ := X.small
  obtain ⟨αm, am, αn, an, Bm, Bn, g₀, f, Qm, Qn, φ, hBm, hBn, hm, hn, hiso, hlo, hhi, hf, hQm,
    hQn, hφ, K, hK₁, hK₂⟩ := X.blocks.exists_twist_letters hε hε' hgP hq hβ hd
  obtain ⟨g, gL₁, H, hg, hgD, -, hHc, hH0, hconj, hgH⟩ := X.exists_twist_of_letters hDF Φ he heL
    heA heA' hchart hq hBm hBn hm hn hiso hlo hhi hf hQm hQn hφ
    (fun h => let ⟨h₁, h₂, h₃, _⟩ := hK₁ h; ⟨h₁, h₂, h₃⟩)
    (fun h => let ⟨h₁, h₂, h₃, _⟩ := hK₂ h; ⟨h₁, h₂, h₃⟩)
  obtain ⟨jm, hjm⟩ := X.blocks.exists_levelId Bm hm
  obtain ⟨jn', hjn'⟩ := Bn.exists_levelId X.blocks hn.symm
  -- the model carries the middle level to the level
  let eK : C(↥(X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}), L) :=
    ⟨fun x => ⟨e x, heL.le (mem_image_of_mem _ x.2)⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hband : ∀ j : ℤ, ∀ y ∈ band j, (eK (X.blocks.stripMap hε hε' hgP j y) : M) = Φ.bandMap j y :=
    fun j y hy => (Φ.bandMap_eq_of_chart hε hε' hgP e.continuous hchart j hy).symm
  let ι : Fin 3 → Multiplicative (ℤ × ℤ) →* PartsGroup := fun i =>
    Monoid.CoprodI.of (M := fun _ : Fin 3 => Multiplicative (ℤ × ℤ)) (i := i)
  let Q : Subgroup PartsGroup := (ι q).range
  let R : Subgroup PartsGroup := (ι r).range
  have hcomm : ∀ i : Fin 3, ∀ x ∈ (ι i).range, ∀ y ∈ (ι i).range, Commute x y := by
    rintro i _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact (Commute.all v w).map _
  have hedge : ∀ {j m : ℤ}, (m = j ∨ m = j + 1) → ∀ y : ℝ, ((m : ℝ) / 2, y) ∈ band j :=
    fun {j m} h y => by
      refine mem_band.2 ?_
      rcases h with rfl | rfl <;> push_cast <;> constructor <;> linarith
  have hcorner : ∀ {j m : ℤ}, (m = j ∨ m = j + 1) → ∀ n : ℤ,
      (eK (X.blocks.stripMap hε hε' hgP j ((m : ℝ) / 2, (n : ℝ) - 1 / 4)) : M) ∈ F :=
    fun {j m} h n => by
    rw [hband j _ (hedge h _), show (n : ℝ) - 1 / 4 = ((n - 1 : ℤ) : ℝ) + 3 / 4 by push_cast; ring,
      Φ.bandMap_corner, Φ.bank_mem_dividing _ (sideSpot_mem 0 false), Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  have hmem : ∀ {j m m' : ℤ}, (m = j ∨ m = j + 1) → (m' = j ∨ m' = j + 1) → ∀ n n' : ℤ,
      X.blocks.stripValue hε hε' hgP (fun _ _ p => Ψ₀ _ _ (p.map eK.continuous)) j
        ((m : ℝ) / 2, (n : ℝ) - 1 / 4) ((m' : ℝ) / 2, (n' : ℝ) - 1 / 4) ∈
        if stripPart j = q then Q else R := by
    intro j m m' hm hm' n n'
    have hj0 : stripPart j ≠ 0 := by unfold stripPart; split_ifs <;> decide
    obtain ⟨W, S, hW⟩ := hG _ hj0
    obtain ⟨v, hv⟩ := Φ.exists_partLetter_eq hW (fun p v => hval _ hj0 p v)
      (((Path.segment ((m : ℝ) / 2, (n : ℝ) - 1 / 4) ((m' : ℝ) / 2, (n' : ℝ) - 1 / 4)).map
        (X.blocks.stripMap hε hε' hgP j).continuous).map eK.continuous)
      (hcorner hm n) (hcorner hm' n')
      fun s => (hband j _ ((convex_band j).lineMap_mem (hedge hm _) (hedge hm' _) s.2)).symm ▸
        (Φ.bandMap_mem ((convex_band j).lineMap_mem (hedge hm _) (hedge hm' _) s.2)).1
    show Ψ₀ _ _ _ ∈ _
    rw [hv]
    split_ifs with hj
    · exact hj ▸ ⟨Multiplicative.ofAdd v, rfl⟩
    · have hjr : stripPart j = r :=
        (by decide : ∀ a b c : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → c ≠ 0 → c ≠ a → c = b)
          q r _ hq hr hqr hj0 hj
      exact hjr ▸ ⟨Multiplicative.ofAdd v, rfl⟩
  obtain ⟨T, c, hT, hC, hC', hA, hW⟩ := X.blocks.exists_twist_values hε hε' hgP hq hBm hBn hQm
    hQn hn hφ
    hK₁ hK₂ hjm hjn' (hΨ₀.pullback eK) (Q := Q) (R := R) (hcomm q) (hcomm r) hmem hk
  -- the isotopy on the level and its track
  let h : C(L, L) := ⟨fun x => ⟨g x, hg.image_level.le (mem_image_of_mem _ x.2)⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let E : ContinuousMap.Homotopy gL₁ h :=
    { toFun := fun p => H p.1 (gL₁ p.2)
      continuous_toFun := hHc.comp (continuous_fst.prodMk (gL₁.continuous.comp continuous_snd))
      map_zero_left := fun x => by simp [hH0]
      map_one_left := fun x => Subtype.ext (hgH x).symm }
  let c' : L → PartsGroup := fun x => c * Ψ₀ _ _ (E.evalAt x)
  have hgauge : ∀ {x y : L} (p : Path x y), c' x * Ψ₀ _ _ (p.map h.continuous) * (c' y)⁻¹ =
      c * Ψ₀ _ _ (p.map gL₁.continuous) * c⁻¹ := fun {x y} p => by
    have he := hΨ₀.congr_homotopic (Path.Homotopic.map_trans_evalAt E p)
    rw [hΨ₀.1 _ _ (fun _ => mem_univ _) (fun _ => mem_univ _),
      hΨ₀.1 _ _ (fun _ => mem_univ _) (fun _ => mem_univ _)] at he
    simp only [c']
    calc _ = c * (Ψ₀ _ _ (E.evalAt x) * Ψ₀ _ _ (p.map h.continuous)) *
          (Ψ₀ _ _ (E.evalAt y))⁻¹ * c⁻¹ := by group
      _ = _ := by rw [← he]; group
  have hgD' : ⇑g⁻¹ '' D ∩ L = D ∩ L := by
    have hi : ∀ S : Set M, ⇑g⁻¹ '' (g '' S) = S := fun S => g.toEquiv.symm_image_image S
    conv_lhs => rw [← hi L, hg.image_level]
    rw [← image_inter g⁻¹.injective]
    conv_lhs => rw [← hgD, ← hg.image_level]
    rw [← image_inter g.injective, hi]
  refine ⟨g⁻¹, h, c', Q, R, T, hg.inv, hgD', fun x => g.symm_apply_apply x, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨Multiplicative.toAdd v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨Multiplicative.toAdd v, rfl⟩
  have key : ∀ j : ℤ, ∀ a ∈ band j, ∀ b ∈ band j,
      c' _ * Ψ₀ _ _ ((Φ.bandPath j a b).map h.continuous) * (c' _)⁻¹ =
        c * X.blocks.stripValue hε hε' hgP
          (fun _ _ p => Ψ₀ _ _ ((p.map (jn'.comp (f.comp jm)).continuous).map eK.continuous))
          j a b * c⁻¹ := fun j a ha b hb => by
    rw [hgauge]
    congr 2
    refine VanKampen.congr_of_forall_eq Ψ₀ _ _ fun s => Subtype.ext ?_
    show (gL₁ (Φ.bandLift j (AffineMap.lineMap a b (s : ℝ))) : M) =
      eK ((jn'.comp (f.comp jm)) (X.blocks.stripMap hε hε' hgP j (AffineMap.lineMap a b (s : ℝ))))
    have hy := (convex_band j).lineMap_mem ha hb s.2
    rw [hconj, Φ.bandLift_coe hy, ← hband j _ hy]
    show e (g₀ (e.symm (e _))) = e (jn' (f (jm _)) : M)
    rw [e.symm_apply_apply, hjn', hf, hjm]
  refine ⟨by simpa using (hΨ₀.pullback h).gauge fun x => (c' x)⁻¹, hT, ?_, ?_, ?_, ?_⟩
  all_goals
    refine (key _ _ (edgeX_mem_band _ _ _) _ (edgeX_mem_band _ _ _)).trans ?_
  · convert hC using 4 <;> norm_num [edgeX_false, edgeX_true]
    ring
  · convert hC' using 4 <;> norm_num [edgeX_false, edgeX_true]
    ring
  · convert hA using 4 <;> norm_num [edgeX_false, edgeX_true]
  · convert hW using 4 <;> norm_num [edgeX_false, edgeX_true]

end LevelBlocks

end Manifold3.SeifertIsotopy

end
