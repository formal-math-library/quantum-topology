/-
Conjugating unit maps of the solid torus which agree on the end into each other.
-/
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Cover
import Canon.Lemmas.SeibergWitten.SolidTorus.Equations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# One structure for each unit map

The disc contracts, so a periodic unit map of three-space is joined to its loop along the core,
and two loops on the sphere miss a common point, so they are conjugate.  Over a compact tube this
gives a conjugator of two periodic unit maps; if they agree and are radial beyond the tube it is
carried outwards along the radii.

## Main definitions

* `SeibergWitten.SolidTorus.discScale`: the scaling of the plane.

## Main results

* `SeibergWitten.SolidTorus.IsSolidTorusCover.exists_conjugator`: the conjugator.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Quaternion Manifold Real

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The point with its plane part scaled. -/
def discScale (t : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![y 0, t * y 1, t * y 2]

theorem discScale_one (y : Fin 3 → ℝ) : discScale 1 y = y := by
  funext i
  fin_cases i <;> simp [discScale]

theorem coreDistSq_discScale (t : ℝ) (y : Fin 3 → ℝ) :
    coreDistSq (discScale t y) = t ^ 2 * coreDistSq y := by
  simp [discScale, coreDistSq]
  ring

theorem discScale_add (t c : ℝ) (y : Fin 3 → ℝ) :
    discScale t (y + Pi.single 0 c) = discScale t y + Pi.single 0 c := by
  funext i
  fin_cases i <;> simp [discScale]

theorem contDiff_discScale {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℝ × (Fin 3 → ℝ) => discScale p.1 p.2 :=
  contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_pi.1 contDiff_snd 0
    · exact contDiff_fst.mul (contDiff_pi.1 contDiff_snd 1)
    · exact contDiff_fst.mul (contDiff_pi.1 contDiff_snd 2)

/-- The conjugation of two maps which are nowhere antipodal. -/
theorem exists_conjugator_of_not_antipodal {a b : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (ha1 : ∀ y, a y ⬝ᵥ a y = 1)
    (hb1 : ∀ y, b y ⬝ᵥ b y = 1) (hab : ∀ y, a y ≠ -b y) {c : Fin 3 → ℝ} (hap : Periodic a c)
    (hbp : Periodic b c) :
    ∃ g : (Fin 3 → ℝ) → ℍ[ℝ], ContDiff ℝ ∞ g ∧ Periodic g c ∧
      ∀ y, normSq (g y) = 1 ∧ imQ (b y) = star (g y) * imQ (a y) * g y := by
  have hpos : ∀ y, 0 < 1 + a y ⬝ᵥ b y := fun y => by
    by_contra h
    push Not at h
    refine hab y (funext fun j => ?_)
    have h1 := ha1 y
    have h2 := hb1 y
    simp only [dotProduct, Fin.sum_univ_three] at h1 h2 h
    fin_cases j <;> simp <;>
      nlinarith [sq_nonneg (a y 0 + b y 0), sq_nonneg (a y 1 + b y 1), sq_nonneg (a y 2 + b y 2)]
  refine ⟨fun y => (√(2 * (1 + a y ⬝ᵥ b y)))⁻¹ • (1 - imQ (a y) * imQ (b y)), ?_, fun y => ?_,
    fun y => star_turn_mul_imQ_mul_turn (ha1 y) (hb1 y) (hpos y)⟩
  · have hd : ContDiff ℝ ∞ fun y => a y ⬝ᵥ b y :=
      ContDiff.sum fun j _ => (contDiff_pi.1 ha j).mul (contDiff_pi.1 hb j)
    exact ((((contDiff_const.mul (contDiff_const.add hd))).sqrt fun y => by
      have := hpos y; positivity).inv fun y => (sqrt_pos.2 (by have := hpos y; positivity)).ne').smul
        (contDiff_const.sub ((imQCLM.contDiff.comp ha).mul (imQCLM.contDiff.comp hb)))
  · simp only [hap y, hbp y]

namespace IsSolidTorusCover

variable {ℓ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {Φ : (Fin 3 → ℝ) → M} (hΦ : IsSolidTorusCover I ℓ Φ)
include hΦ

/-- **Contracting the disc**: over a compact set a periodic unit map is conjugate to its loop
along the core. -/
theorem exists_conjugator_core {v : (Fin 3 → ℝ) → Fin 3 → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hvp : Periodic v (Pi.single 0 ℓ)) {K : Set M} (hK : IsCompact K) :
    ∃ (W : Set M) (g : M → ℍ[ℝ]), IsOpen W ∧ K ⊆ W ∧ ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ g W ∧
      ∀ y, Φ y ∈ W → normSq (g (Φ y)) = 1 ∧
        imQ (v y) = star (g (Φ y)) * imQ (v (discScale 0 y)) * g (Φ y) := by
  have hs : ∀ t : ℝ, ContDiff ℝ ∞ fun y => v (discScale t y) := fun t =>
    hv.comp (contDiff_discScale.comp (contDiff_const.prodMk contDiff_id))
  have hp : ∀ t : ℝ, Periodic (fun y => v (discScale t y)) (Pi.single 0 ℓ) := fun t y => by
    simp only [discScale_add]
    exact hvp _
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) Φ) :=
    IsOpenQuotientMap.id.prodMap ⟨hΦ.surjective, hΦ.contMDiff.continuous,
      hΦ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap⟩
  have hN : Continuous fun p : ℝ × M => coverMap Φ (fun y => v (discScale p.1 y)) p.2 := by
    rw [← hq.continuous_comp_iff]
    refine (hv.continuous.comp (contDiff_discScale (n := 0)).continuous).congr fun p => ?_
    exact (hΦ.coverMap_apply (hp p.1) p.2).symm
  have : SigmaCompactSpace M :=
    ⟨hΦ.surjective.range_eq ▸ isSigmaCompact_range hΦ.contMDiff.continuous⟩
  obtain ⟨W, g, hW, hKW, hg, hgW⟩ := exists_conjugating_of_continuousOn (I := I) hK
    (N := fun t x => coverMap Φ (fun y => v (discScale t y)) x) hN.continuousOn
    (fun t _ x _ => hv1 _) (hΦ.contMDiff_coverMap (hp 0) (hs 0))
    (hΦ.contMDiff_coverMap (hp 1) (hs 1)) (fun x => hv1 _) (fun x => hv1 _)
    (fun x _ => rfl) (fun x _ => rfl)
  refine ⟨W, g, hW, hKW, hg, fun y hy => ⟨(hgW _ hy).1, ?_⟩⟩
  have h := (hgW _ hy).2
  rwa [hΦ.coverMap_apply (hp 0), hΦ.coverMap_apply (hp 1), discScale_one] at h

/-- **The conjugator**: periodic unit maps which agree and are radial far from the core are
conjugate by a periodic map to the unit quaternions. -/
theorem exists_conjugator {n v : (Fin 3 → ℝ) → Fin 3 → ℝ} (hn : ContDiff ℝ ∞ n)
    (hv : ContDiff ℝ ∞ v) (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hnp : Periodic n (Pi.single 0 ℓ)) (hvp : Periodic v (Pi.single 0 ℓ)) {T : ℝ} (hT : 0 < T)
    (hend : ∀ y, T ≤ coreDistSq y → v y = n y)
    (hrad : ∀ (t : ℝ) (y : Fin 3 → ℝ), 0 < t → T ≤ coreDistSq y → T ≤ t ^ 2 * coreDistSq y →
      n (discScale t y) = n y) :
    ∃ g : (Fin 3 → ℝ) → ℍ[ℝ], ContDiff ℝ ∞ g ∧ Periodic g (Pi.single 0 ℓ) ∧
      ∀ y, normSq (g y) = 1 ∧ imQ (v y) = star (g y) * imQ (n y) * g y := by
  obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact_forall_mem (T + 1)
  obtain ⟨W₁, g₁, hW₁, hK₁, hg₁, hc₁⟩ := hΦ.exists_conjugator_core hn hn1 hnp hK
  obtain ⟨W₂, g₂, hW₂, hK₂, hg₂, hc₂⟩ := hΦ.exists_conjugator_core hv hv1 hvp hK
  -- a direction missed by both loops
  have hloop : ∀ {w : (Fin 3 → ℝ) → Fin 3 → ℝ}, ContDiff ℝ ∞ w →
      ContDiff ℝ 1 fun p : ℝ × ℝ => p.2 • w ![p.1, 0, 0] := fun hw =>
    contDiff_snd.smul ((hw.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_pi.2 fun i => by
      fin_cases i <;> [exact contDiff_fst; exact contDiff_const; exact contDiff_const]))
  obtain ⟨x, hx⟩ := (dense_compl_of_dimH_lt_finrank (E := Fin 3 → ℝ)
    (s := range (fun p : ℝ × ℝ => p.2 • n ![p.1, 0, 0]) ∪
      range (fun p : ℝ × ℝ => p.2 • v ![p.1, 0, 0])) (by
    rw [dimH_union]
    refine (max_le (hloop hn).dimH_range_le (hloop hv).dimH_range_le).trans_lt ?_
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    norm_num)).nonempty
  simp only [mem_compl_iff, mem_union, mem_range, not_or, not_exists] at hx
  have hx0 : x ≠ 0 := fun h => hx.1 (0, 0) (by simp [h])
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, mul_self_pos.2 hj⟩
  set p : Fin 3 → ℝ := (√(x ⬝ᵥ x))⁻¹ • x
  have hp1 : p ⬝ᵥ p = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      mul_self_sqrt hxx.le, inv_mul_cancel₀ hxx.ne']
  have hmiss : ∀ {w : (Fin 3 → ℝ) → Fin 3 → ℝ}, (∀ z : ℝ × ℝ, z.2 • w ![z.1, 0, 0] ≠ x) →
      ∀ y, w (discScale 0 y) ≠ p := fun {w} hw y he => hw (y 0, √(x ⬝ᵥ x)) (by
    rw [show (![y 0, 0, 0] : Fin 3 → ℝ) = discScale 0 y by simp [discScale], he, smul_smul,
      mul_inv_cancel₀ (sqrt_pos.2 hxx).ne', one_smul])
  have hsc : ∀ {w : (Fin 3 → ℝ) → Fin 3 → ℝ}, ContDiff ℝ ∞ w →
      ContDiff ℝ ∞ fun y => w (discScale 0 y) := fun hw =>
    hw.comp (contDiff_discScale.comp (contDiff_const.prodMk contDiff_id))
  have hpc : ∀ {w : (Fin 3 → ℝ) → Fin 3 → ℝ}, Periodic w (Pi.single 0 ℓ) →
      Periodic (fun y => w (discScale 0 y)) (Pi.single 0 ℓ) := fun hw y => by
    simp only [discScale_add]
    exact hw _
  obtain ⟨T₁, hT₁, hT₁p, hT₁c⟩ := exists_conjugator_of_not_antipodal (b := fun _ => -p)
    (hsc hn) contDiff_const (fun y => hn1 _) (fun _ => by simp [hp1])
    (fun y => by simpa using hmiss hx.1 y) (hpc hnp) (fun _ => rfl)
  obtain ⟨T₂, hT₂, hT₂p, hT₂c⟩ := exists_conjugator_of_not_antipodal (a := fun _ => -p)
    contDiff_const (hsc hv) (fun _ => by simp [hp1]) (fun y => hv1 _)
    (fun y h => hmiss hx.2 y (neg_injective h).symm) (fun _ => rfl) (hpc hvp)
  -- the conjugator over the tube, carried outwards
  set χ : ℝ → ℝ := fun σ => smoothTransition (σ - T)
  set lam : (Fin 3 → ℝ) → ℝ := fun y =>
    (1 - χ (coreDistSq y)) + χ (coreDistSq y) * √(T / coreDistSq y)
  have hlam : ContDiff ℝ ∞ lam := contDiff_iff_contDiffAt.2 fun y => by
    rcases lt_or_ge (coreDistSq y) T with h | h
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(contDiff_coreDistSq (n := ∞)).continuous.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds h)] with z hz
      have hz' : coreDistSq z < T := hz
      simp [lam, χ, smoothTransition.zero_of_nonpos (show coreDistSq z - T ≤ 0 by linarith)]
    · have hpos : 0 < coreDistSq y := hT.trans_le h
      have hχ : ContDiffAt ℝ ∞ (fun z => χ (coreDistSq z)) y :=
        (smoothTransition.contDiff.comp (contDiff_coreDistSq.sub contDiff_const)).contDiffAt
      exact (contDiffAt_const.sub hχ).add (hχ.mul ((contDiffAt_const.div
        contDiff_coreDistSq.contDiffAt hpos.ne').sqrt (div_ne_zero hT.ne' hpos.ne')))
  set S : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => discScale (lam y) y
  have hSs : ContDiff ℝ ∞ S := contDiff_discScale.comp (hlam.prodMk contDiff_id)
  have hScase : ∀ y, (coreDistSq y ≤ T ∧ S y = y) ∨ (T ≤ coreDistSq y ∧ 0 < lam y ∧
      T ≤ lam y ^ 2 * coreDistSq y ∧ lam y ^ 2 * coreDistSq y ≤ T + 1) := fun y => by
    rcases le_or_gt (coreDistSq y) T with h | h
    · refine Or.inl ⟨h, ?_⟩
      simp [S, lam, χ, smoothTransition.zero_of_nonpos (sub_nonpos.2 h), discScale_one]
    have hpos : 0 < coreDistSq y := hT.trans h
    have ha : √(T / coreDistSq y) ≤ 1 := sqrt_le_one.2 ((div_le_one hpos).2 h.le)
    have ha0 : 0 < √(T / coreDistSq y) := sqrt_pos.2 (div_pos hT hpos)
    have ha2 : √(T / coreDistSq y) ^ 2 * coreDistSq y = T := by
      rw [sq_sqrt (div_pos hT hpos).le, div_mul_cancel₀ _ hpos.ne']
    have hχ0 := smoothTransition.nonneg (coreDistSq y - T)
    have hχ1 := smoothTransition.le_one (coreDistSq y - T)
    have hlo : √(T / coreDistSq y) ≤ lam y := by simp only [lam, χ]; nlinarith
    refine Or.inr ⟨h.le, ha0.trans_le hlo, ?_, ?_⟩
    · calc T = √(T / coreDistSq y) ^ 2 * coreDistSq y := ha2.symm
        _ ≤ lam y ^ 2 * coreDistSq y := by gcongr
    · rcases le_or_gt (coreDistSq y) (T + 1) with h1 | h1
      · have hhi : lam y ≤ 1 := by simp only [lam, χ]; nlinarith
        calc lam y ^ 2 * coreDistSq y ≤ 1 ^ 2 * coreDistSq y := by
              gcongr
          _ ≤ T + 1 := by linarith
      · simp only [lam, χ, smoothTransition.one_of_one_le (show 1 ≤ coreDistSq y - T by linarith),
          sub_self, zero_add, one_mul, ha2]
        linarith
  have hSK : ∀ y, Φ (S y) ∈ K := fun y => hKmem _ <| show coreDistSq (S y) ≤ T + 1 by
    rcases hScase y with ⟨h, he⟩ | ⟨-, -, -, h⟩
    · rw [he]; linarith
    · simpa only [S, coreDistSq_discScale] using h
  set G : (Fin 3 → ℝ) → ℍ[ℝ] := fun y =>
    star (g₁ (Φ (S y))) * T₁ (S y) * (T₂ (S y) * g₂ (Φ (S y)))
  refine ⟨G, ?_, fun y => ?_, fun y => ?_⟩
  · have hΦS : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) I ∞ fun y => Φ (S y) :=
      hΦ.contMDiff.comp hSs.contMDiff
    have h1 : ContDiff ℝ ∞ fun y => g₁ (Φ (S y)) :=
      (hg₁.comp_contMDiff hΦS fun y => hK₁ (hSK y)).contDiff
    have h2 : ContDiff ℝ ∞ fun y => g₂ (Φ (S y)) :=
      (hg₂.comp_contMDiff hΦS fun y => hK₂ (hSK y)).contDiff
    exact ((starQuaternionCLM.contDiff.comp h1).mul (hT₁.comp hSs)).mul
      ((hT₂.comp hSs).mul h2)
  · have hS : S (y + Pi.single 0 ℓ) = S y + Pi.single 0 ℓ := by
      simp only [S, lam, coreDistSq, ← discScale_add]
      simp
    have hΦp : Φ (S y + Pi.single 0 ℓ) = Φ (S y) := by
      simpa using hΦ.add_single (S y) 1
    simp only [G, hS, hΦp, hT₁p (S y), hT₂p (S y)]
  · obtain ⟨hn₁, he₁⟩ := hc₁ (S y) (hK₁ (hSK y))
    obtain ⟨hn₂, he₂⟩ := hc₂ (S y) (hK₂ (hSK y))
    obtain ⟨hm₁, hf₁⟩ := hT₁c (S y)
    obtain ⟨hm₂, hf₂⟩ := hT₂c (S y)
    refine ⟨by simp [G, map_mul, hn₁, hn₂, hm₁, hm₂], ?_⟩
    have hb : ∀ z, v y = v z ∧ n y = n z → imQ (v z) =
        star (G y) * imQ (n z) * G y → imQ (v y) = star (G y) * imQ (n y) * G y := by
      rintro z ⟨h1, h2⟩ h
      rw [h1, h2, h]
    refine hb (S y) ?_ ?_
    · rcases hScase y with ⟨-, he⟩ | ⟨h, hl, hlo, -⟩
      · rw [he]
        exact ⟨rfl, rfl⟩
      · have hr := hrad _ _ hl h hlo
        refine ⟨?_, hr.symm⟩
        rw [hend y h, hend _ (by simpa only [S, coreDistSq_discScale] using hlo)]
        exact hr.symm
    · have hback : imQ (n (discScale 0 (S y))) =
          g₁ (Φ (S y)) * imQ (n (S y)) * star (g₁ (Φ (S y))) := by
        rw [he₁, ← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, hn₁, Quaternion.coe_one,
          one_mul, mul_assoc, Quaternion.self_mul_star, hn₁, Quaternion.coe_one, mul_one]
      rw [he₂, hf₂, hf₁, hback]
      simp only [G, star_mul, star_star, mul_assoc]

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
