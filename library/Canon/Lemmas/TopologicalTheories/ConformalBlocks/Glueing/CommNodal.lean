/-
Nodal bounds and lifts of the sewing parameter on the plumbed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Factor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.NodalBounds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathBounds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommExactParts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommMotion

/-!
# The data of a second plumbing

Let two points of a glued surface lie over points other than those of the glueing.  On the curves
plumbed with a small parameter the branch functions at these points, together with the field
across the node, give bounded nodal functions and a lift of the parameter of a second plumbing by
functions times one field, with constants independent of the first parameter.

## Main results

* `FarTopology.ConformalBlocks.exists_plumbedNodalData`: the data.
-/

noncomputable section

open BordismB CFT Set Metric
open scoped Manifold

namespace FarTopology.ConformalBlocks

variable {S S₁ : MarkedSurface} {m : ℕ} {p q a b : S.points} {a₁ b₁ : S₁.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Nodal bounds and lifts of the second parameter on the plumbed curves**, uniform in the
first. -/
theorem exists_plumbedNodalData (G : S.Glueing p q c S₁) (k : PointedCurve S m)
    (ha : G.collapse a₁ = a) (hb : G.collapse b₁ = b) (hab : a₁ ≠ b₁) (hpq : p ≠ q)
    (hx : ∀ x, ∃ i j, i ≠ j ∧
      k.point (Sum.inr i) ∈ connectedComponent (α := S.surface.carrier) x ∧
      k.point (Sum.inr j) ∈ connectedComponent (α := S.surface.carrier) x) {r : ℝ}
    (hr : IsDiscRadius k.insertion r) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ R⁻¹ ≤ r ∧ r ≤ R ∧
      ∀ δ ∈ Ioc 0 r, ∃ s₁ > (0 : ℝ), ∀ (s : ℝ) (w : S₁.surface.carrier → ℂ)
        (k₁ : PointedCurve S₁ m), IsBandCurve G k s δ w k₁ → PointedCurve.IsPlumbed G k s k₁ →
        IsDiscRadius k₁.insertion r → s < s₁ →
          HasNodalBounds k₁ a₁ b₁ r n M R ∧
          ∃ (L : ℕ → PointIndex S₁ m → LaurentSeries ℂ) (Vv : ∀ y, TangentSpace (𝓡 2) y)
            (v : PointIndex S₁ m → LaurentSeries ℂ) (f : ℕ → markedFunctions k₁.insertion),
            IsSewingLift a₁ b₁ 1 L n M R ∧ PointedCurve.IsMotion (fun _ => k₁) 0 Vv v ∧
            (∀ j t, ∃ V, PointedCurve.IsMotion (fun _ => k₁) t V (L j)) ∧
            ∀ j, 1 ≤ j → L j = expansionHom k₁.insertion (f j) * v ∧
              ∀ y ∈ discExterior k₁.insertion r, ‖(f j).1 y‖ ≤ M * R ^ j := by
  classical
  let br : Bool → PointIndex S₁ m := fun β => Sum.inl (cond β b₁ a₁)
  have hbr : Function.Injective br := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, absurd (Sum.inl_injective h) hab, absurd (Sum.inl_injective h).symm hab, rfl]
  have hga : ∀ β, glueingPointIndex (m := m) G (br β) = Sum.inl (cond β b a) := by
    rintro (_ | _)
    exacts [congrArg Sum.inl (Subtype.ext ha), congrArg Sum.inl (Subtype.ext hb)]
  -- branch functions, monomials and the field
  obtain ⟨n₁, M₁, R₁, σ₁, u₁, hM₁, hR₁, hσ₁, -, hbranch⟩ := exists_plumbedBranchFunctions G k br hbr
    hpq (fun x => let ⟨i, _, _, hi, _⟩ := hx x; ⟨i, fun β => Sum.inl_ne_inr, hi⟩) hr
  have hmono : ∀ i, i ∉ range br → ∃ (n : ℕ) (M R σ : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ 0 < σ ∧
      ∀ s k₁, PointedCurve.IsPlumbed G k s k₁ → IsDiscRadius k₁.insertion r → s < σ →
        ∀ l : ℕ, ∃ f : markedFunctions k₁.insertion,
          (∀ β, ∀ j ≤ (0 : ℤ), (expansionHom k₁.insertion f (br β)).coeff j = 0) ∧
          (∀ j < (0 : ℤ), (expansionHom k₁.insertion f i).coeff j =
            if j = -(l : ℤ) then 1 else 0) ∧
          (∀ i', i' ≠ i → i' ∉ range br → ∀ j < -(n : ℤ),
            (expansionHom k₁.insertion f i').coeff j = 0) ∧
          ∀ y ∈ discExterior k₁.insertion r, ‖f.1 y‖ ≤ M * R ^ l := fun i hi => by
    let β₁ : Option Bool → PointIndex S₁ m := fun o => o.elim i br
    have hβ₁ : Function.Injective β₁ := by
      rintro (_ | β) (_ | β') h
      exacts [rfl, absurd ⟨β', h.symm⟩ hi, absurd ⟨β, h⟩ hi, congrArg some (hbr h)]
    obtain ⟨n, M, R, σ, u, hM, hR, hσ, -, hf⟩ := exists_plumbedBranchFunctions G k β₁ hβ₁ hpq
      (fun x => by
        obtain ⟨i₁, i₂, hne, h₁, h₂⟩ := hx x
        by_cases h : i = Sum.inr i₁
        · refine ⟨i₂, ?_, h₂⟩
          rintro (_ | β) e
          exacts [hne (Sum.inr_injective (h.symm.trans e)), Sum.inl_ne_inr e]
        · refine ⟨i₁, ?_, h₁⟩
          rintro (_ | β) e
          exacts [h e, Sum.inl_ne_inr e]) hr
    refine ⟨n, M, R, σ, hM, hR, hσ, fun s k₁ hpl hr₁ hs l => ?_⟩
    obtain ⟨f, hjet, hpole, hbd, -⟩ := hf s k₁ hpl hr₁ hs none (-(l : ℤ)) (by omega)
    refine ⟨f, fun β j hj => (hjet (some β) j (by omega)).trans (if_neg fun e => by simp at e),
      fun j hj => (hjet none j (by omega)).trans (if_congr (and_iff_right rfl) rfl rfl),
      fun i' hi' hib j hj => hpole i' ?_ j hj, fun y hy => by simpa using hbd y hy⟩
    rintro ⟨_ | β, e⟩
    exacts [hi' e.symm, hib ⟨β, e⟩]
  choose n₂ M₂ R₂ σ₂ hM₂ hR₂ hσ₂ hmono using hmono
  obtain ⟨n₄, hn₄⟩ := Finite.exists_le fun i : {i // i ∉ range br} => n₂ i.1 i.2
  obtain ⟨M₄, hM₄⟩ := Finite.exists_le fun i : {i // i ∉ range br} => M₂ i.1 i.2
  obtain ⟨R₄, hR₄⟩ := Finite.exists_le fun i : {i // i ∉ range br} => R₂ i.1 i.2
  obtain ⟨C₄, hC₄⟩ := Finite.exists_le fun i : {i // i ∉ range br} => (σ₂ i.1 i.2)⁻¹
  obtain ⟨n₀, Mf, Rf, σ₃, a₀, ℓ, hMf, hσ₃, ha₀, hσR, hlift, hunit, hfield⟩ :=
    exists_plumbedUnitField G k ha hb hab hpq
      (fun x => let ⟨i, _, _, hi, _⟩ := hx x; ⟨i, hi⟩) hr
  have hRf : 1 ≤ Rf := hlift.one_le
  set Mv : ℝ := 2 * Mf
  set Ri : ℝ := (1 + Mv / a₀) * Rf
  set N : ℕ := max n₁ n₀
  set Mu : ℝ := max M₁ (max Mv a₀⁻¹) * R₁
  set Ru : ℝ := max (max r r⁻¹) (max R₁ (max Rf Ri))
  have hMv : 0 ≤ Mv := by positivity
  have hM₁R : M₁ ≤ Mu :=
    (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_of_le_left hM₁) hR₁)
  have hMu : 0 ≤ Mu := hM₁.trans hM₁R
  have hR₁u : R₁ ≤ Ru := (le_max_left _ _).trans (le_max_right _ _)
  have hRu : 1 ≤ Ru := hR₁.trans hR₁u
  obtain ⟨n', M', R', hM', hR', hker⟩ := exists_fieldKernels N hMu hRu
  obtain ⟨R'', hR'', hflift⟩ := exists_fieldLift n' hM' hR'
  set n := max (max n₁ n₄) n'
  set M := max (max M₁ M₄) M'
  set R := max (max R₁ R₄) (max R'' Ru)
  have hM : 0 ≤ M := le_max_of_le_right hM'
  have hR : 1 ≤ R := hR₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hru : r ≤ Ru ∧ r⁻¹ ≤ Ru :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  have hrR : Ru ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨n, M, R, hM, hR, inv_le_of_inv_le₀ hr.pos (hru.2.trans hrR), hru.1.trans hrR,
    fun δ hδ => ?_⟩
  obtain ⟨σ₅, hσ₅, hfield⟩ := hfield δ hδ.1 hδ.2
  refine ⟨min (min σ₁ (max C₄ 1)⁻¹) (min σ₃ σ₅), by positivity,
    fun s w k₁ hband hpl hr₁ hs => ?_⟩
  simp only [lt_min_iff] at hs
  obtain ⟨⟨hs₁, hs₄⟩, hs₃, hs₅⟩ := hs
  have hs0 : 0 < s := hband.parameter_pos
  let P := k₁.insertion
  choose F hFj hFp hFb hFe using hbranch s k₁ hpl hr₁ hs₁
  have hout : ∀ i, i ≠ Sum.inl a₁ → i ≠ Sum.inl b₁ → i ∉ range br := fun i hia hib => by
    rintro ⟨_ | _, e⟩
    exacts [hia e.symm, hib e.symm]
  have hle : ∀ {x y u v : ℝ} (e : ℕ), 0 ≤ u → x ≤ y → u ≤ v → 0 ≤ y →
      x * u ^ e ≤ y * v ^ e := fun {x y u v} e hu hxy huv hy =>
    mul_le_mul hxy (pow_le_pow_left₀ hu huv e) (pow_nonneg hu e) hy
  refine ⟨⟨hr₁, fun β l hl => ⟨F β (-(l : ℤ)) (by omega),
    fun β' j hj => hFj β _ (by omega) β' j (by omega),
    fun i hia hib j hj => hFp β _ (by omega) i (hout i hia hib) j (by omega),
    fun y hy => (hFb β _ (by omega) y hy).trans ?_⟩, fun i hia hib l hl => ?_⟩, ?_⟩
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact hle _ (zero_le_one.trans hR₁) ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_left _ _)) hM
  · have hi := hout i hia hib
    have hsi : s < σ₂ i hi := hs₄.trans_le (inv_le_of_inv_le₀ (hσ₂ i hi)
      ((hC₄ ⟨i, hi⟩).trans (le_max_left _ _)))
    obtain ⟨φ, hφ0, hφi, hφp, hφb⟩ := hmono i hi s k₁ hpl hr₁ hsi l
    have hn : n₂ i hi ≤ n := (hn₄ ⟨i, hi⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    refine ⟨φ, (mem_nodalFunctions_iff P _ _).2 ⟨fun β j hj => ?_,
      (hφ0 false 0 le_rfl).trans (hφ0 true 0 le_rfl).symm⟩, fun j hj => hφi j (by omega),
      fun i' hi' hia' hib' j hj => hφp i' hi' (hout i' hia' hib') j (by omega),
      fun y hy => (hφb y hy).trans (hle _ (zero_le_one.trans (hR₂ i hi))
        ((hM₄ ⟨i, hi⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
        ((hR₄ ⟨i, hi⟩).trans ((le_max_right _ _).trans (le_max_left _ _))) hM)⟩
    cases β
    exacts [hφ0 false j hj.le, hφ0 true j hj.le]
  -- the field and its inverse at the branches
  set v : PointIndex S₁ m → LaurentSeries ℂ :=
    fun i => liftSum ℓ n₀ (s : ℂ) (glueingPointIndex G i)
  have hsn : ‖(s : ℂ)‖ < σ₃ := by rwa [Complex.norm_of_nonneg hs0.le]
  have hvg : ∀ i (j : ℤ), ‖(v i).coeff j‖ ≤ Mv * Rf ^ j.natAbs := fun i j =>
    (differentiableOn_coeff_liftSum ℓ n₀ hRf hσR (glueingPointIndex G i)
      (fun l j => hlift.growth l _ j) j).2 _ (mem_ball_zero_iff.2 hsn)
  have hv0 : ∀ β, (∀ j < (0 : ℤ), (v (br β)).coeff j = 0) ∧ a₀ ≤ ‖(v (br β)).coeff 0‖ :=
    fun β => by simpa only [v, hga β] using hunit (s : ℂ) hsn β
  have hinv := fun β => LaurentSeries.norm_coeff_inv_le (zero_le_one.trans hRf) ha₀ (hv0 β).1
    (hv0 β).2 fun j => by simpa using hvg (br β) (j : ℤ)
  have hunitField : IsUnitField a₁ b₁ N Mu Ru v fun β => (v (br β))⁻¹ := by
    refine ⟨fun i j hj => ?_, fun β => (hv0 β).1, fun β => (hinv β).2.1, fun β => (hinv β).1,
      fun i j => (hvg i j).trans ?_, fun β j => ((hinv β).2.2 j).trans ?_⟩
    · simp only [v, coeff_liftSum]
      rw [if_pos (by omega)]
    · exact hle _ (zero_le_one.trans hRf) (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (le_max_of_le_left hM₁) hR₁))
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hMu
    · exact hle _ (by positivity) (((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (le_max_of_le_left hM₁) hR₁))
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hMu
  have hexact : ∀ β (d : ℤ) (hd : d ≤ 1) (B : ℝ), M₁ * R₁ ^ d.natAbs ≤ B →
      HasExactPart k₁ a₁ b₁ d β N r B (F β d hd) := fun β d hd B hB =>
    ⟨fun β' j hj => hFj β d hd β' j hj,
      fun i hia hib j hj => hFp β d hd i (hout i hia hib) j (by omega),
      fun y hy => (hFb β d hd y hy).trans hB⟩
  obtain ⟨E, hE, -⟩ := hker k₁ (fun β l => F β (-(l : ℤ)) (by omega))
    (fun β d => if hd : (d : ℤ) ≤ 1 then F β d hd else 0) hr₁
    (inv_le_of_inv_le₀ hr.pos hru.2) hru.1 hunitField
    (fun β l _ => hexact β _ _ _ (by
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact hle _ (zero_le_one.trans hR₁) hM₁R hR₁u hMu))
    (fun β d hd => by
      rw [dif_pos (by omega)]
      refine hexact β _ _ _ ((mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hR₁
        (by omega : (d : ℤ).natAbs ≤ 1)).trans_eq (pow_one _)) hM₁).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hR₁))
  set ℓ₀ := expansionHom P (E false 0) * v
  obtain ⟨f, hf, hfb, -⟩ := hflift k₁ ℓ₀ hE
    (fun β j hj => (hE.exact_part β false 0 j hj.le).trans (if_neg fun e => by omega))
    (fun i hia hib => hE.poles false 0 i hia hib)
    (fun i j => (hE.growth false 0 i j).trans_eq (by rw [zero_add]))
  obtain ⟨Vv, hVv⟩ := hfield s w k₁ hband hs₅ _ P.one_mem_expansions 0
  have hR₂' : R'' ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨fun j => if j = 0 then ℓ₀ else expansionHom P (f j) * v, Vv, v, f, ?_,
    by simpa only [one_mul] using hVv, fun j t => ?_,
    fun j hj => ⟨if_neg (by omega), fun y hy => (hfb j y hy).trans
      (hle _ (zero_le_one.trans hR'') (le_max_right _ _) hR₂' hM)⟩⟩
  · have hr1 : (ℓ₀ (Sum.inl a₁)).coeff 1 + (ℓ₀ (Sum.inl b₁)).coeff 1 = 1 := by
      have h₁ := hE.exact_part false false 0 1 le_rfl
      have h₂ := hE.exact_part true false 0 1 le_rfl
      simp only [cond_false, cond_true] at h₁ h₂
      rw [h₁, h₂]
      simp
    rw [hr1] at hf
    exact ⟨hf.branches, hf.left_below, hf.right_below,
      fun l i hia hib j hj => hf.poles l i hia hib j (by omega), hR,
      fun l i j => (hf.growth l i j).trans
        (hle _ (zero_le_one.trans hR'') (le_max_right _ _) hR₂' hM)⟩
  · show ∃ V, PointedCurve.IsMotion (fun _ => k₁) t V
      (if j = 0 then ℓ₀ else expansionHom P (f j) * v)
    split_ifs <;>
      exact hfield s w k₁ hband hs₅ _ ((mem_expansions_iff_expansionHom P).2 ⟨_, rfl⟩) t

end FarTopology.ConformalBlocks

end
