import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Disc
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.GluedInjective
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Horizontal
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.PartsGlue

/-!
# The surface of slope `0` of a cable of an unknot

If the tube is unknotted and `p ≠ 0`, the rotation of the cable space continues over the
complementary solid torus as a rotation along its core, and the level function as the `q`-th
power of its angle. The surface glued from `q` meridian discs and a level set is a level set of
this flow, so it is injective on fundamental groups and boundary injective.

## Main results

* `Canon.CableSurface.exists_fibration`
* `Canon.CableSurface.glued_discSurface_eq`
* `Canon.CableSurface.exists_straightSurface_of_isUnknottedTube`
-/

noncomputable section

open Set Topology
open scoped Real

namespace Canon.CableSurface

/-- The roots of order `q` of the new value are reached by the copies. -/
theorem exists_copy_of_pow_eq {q : ℕ} (hq : 0 < q) {w : Circle}
    (hw : w ^ q = newValue q 1) : ∃ j : Fin q, w = Circle.exp (π * copyHeight q j) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  rw [← Circle.exp_natCast_mul, newValue, one_pow, one_mul, Circle.exp_eq_exp] at hw
  obtain ⟨m, hm⟩ := hw
  have hj : (m % q).toNat < q := by
    have h1 := Int.emod_nonneg m (b := (q : ℤ)) (by omega)
    have h2 := Int.emod_lt_of_pos m (b := (q : ℤ)) (by omega)
    omega
  refine ⟨⟨_, hj⟩, Circle.exp_eq_exp.2 ⟨m / q + 1, ?_⟩⟩
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hjr : (((m % q).toNat : ℕ) : ℝ) = m - q * (m / q : ℤ) := by
    have h1 : ((m % q).toNat : ℤ) = m - q * (m / q) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg m (by omega)), Int.emod_def]
    exact_mod_cast h1
  rw [copyHeight, hjr, eq_div_iff_mul_eq hq' |>.2 (show θ * q = π * (q + 1) + m * (2 * π) by
    rw [← hm, mul_comm])]
  push_cast
  field_simp
  ring

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {τ : SolidTorus → X}
  {p : ℤ} {q : ℕ} {f : Circle × ℂ → X} (hf : IsOpenEmbedding f)
  (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ))
  (hτ : IsTube τ) (Φ : SolidTorus ≃ₜ knotExterior τ)
  (hΦ : ∀ z : Torus, Φ (SolidTorus.boundaryMap (z.2, z.1)) = hτ.isTubeFamily.boundaryTorus () z)

include hΦ in
/-- The flow and the function of the exterior of the cable that extend the rotation and the level
function of the cable space. -/
theorem exists_fibration :
    ∃ (φ : Flow ℝ (knotExterior (cableTube τ p q (one_le_two.trans hq))))
      (h : C(knotExterior (cableTube τ p q (one_le_two.trans hq)), Circle)),
      (∀ t x, h (φ t x) = Circle.exp ((q * p : ℤ) * t) * h x) ∧
      (∀ m, h (fromCompanion _ m) = (Φ.symm m).1 ^ q) ∧
      (∀ y, h (fromSpace hf hfτ _ hpq y) = levelMap p q p 1 y) ∧
      ∀ t y, φ t (fromSpace hf hfτ _ hpq y) = fromSpace hf hfτ _ hpq
        ((slide p q 0 0).restrict (isInvariant_space_slide p q 0 0) t y) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  set σ := (slide p q 0 0).restrict (isInvariant_space_slide p q 0 0)
  obtain ⟨H, hHX, hHC⟩ := exists_glue hf hfτ hq1 hpq hτ (W := Unit)
    ⟨fun x => (Φ.symm x.2).1 ^ q, by fun_prop⟩ ⟨fun x => levelMap p q p 1 x.2, by fun_prop⟩
    fun _ z y hy => by
      show (Φ.symm _).1 ^ q = _
      rw [← hΦ z, Φ.symm_apply_apply]
      have h := levelMap_torus (p := p) (q := q) 0 hq1 hy
      rw [mul_zero, sub_zero] at h
      exact h.symm ▸ by simp [SolidTorus.boundaryMap, lineAngle]
  obtain ⟨F, hFX, hFC⟩ := exists_glue hf hfτ hq1 hpq hτ (W := ℝ)
    ⟨fun x => fromCompanion hq1 (Φ (Circle.exp (p * x.1) * (Φ.symm x.2).1, (Φ.symm x.2).2)),
      (isEmbedding_fromCompanion hq1).continuous.comp (by fun_prop)⟩
    ⟨fun x => fromSpace hf hfτ hq1 hpq (σ x.1 x.2),
      (isEmbedding_fromSpace hf hfτ hq1 hpq).continuous.comp
        (σ.continuous continuous_fst continuous_snd)⟩
    fun t z y hy => by
      show fromCompanion hq1 _ = fromSpace hf hfτ hq1 hpq _
      rw [← hΦ z, Φ.symm_apply_apply]
      have hz := hΦ (z.1, Circle.exp (p * t) * z.2)
      simp only [SolidTorus.boundaryMap] at hz ⊢
      rw [hz]
      refine Subtype.ext ((coe_boundaryTorus hτ hfτ _).trans (congrArg f ?_))
      show _ = slide p q 0 0 t y.1
      rw [slide_of_weight_eq_one p q 0 0 t (slideWeight_of_norm_eq_one q hq
        (by rw [hy, Circle.norm_coe])), hy]
      simp
  let φ : Flow ℝ (knotExterior (cableTube τ p q hq1)) :=
    { toFun := fun t x => F (t, x)
      cont' := F.continuous
      map_add' := fun s t x => congrFun (eq_of_parts hf hfτ hq1 hpq
        (g := fun x => F (s + t, x)) (g' := fun x => F (s, F (t, x)))
        (fun m => by
          simp only [hFX, ContinuousMap.coe_mk, Φ.symm_apply_apply]
          rw [← mul_assoc, ← Circle.exp_add, mul_add])
        fun y => by simp [hFC, Flow.map_add]) x
      map_zero' := fun x => congrFun (eq_of_parts hf hfτ hq1 hpq
        (g := fun x => F (0, x)) (g' := id) (fun m => by simp [hFX])
        fun y => by simp [hFC]) x }
  refine ⟨φ, ⟨fun x => H ((), x), by fun_prop⟩, fun t => congrFun (eq_of_parts hf hfτ hq1 hpq
    (g := fun x => H ((), F (t, x)))
    (g' := fun x => Circle.exp ((q * p : ℤ) * t) * H ((), x)) (fun m => ?_) fun y => ?_),
    hHX (), hHC (), hFC⟩
  · simp only [hFX, hHX, ContinuousMap.coe_mk, Φ.symm_apply_apply]
    rw [mul_pow, ← Circle.exp_natCast_mul]
    push_cast
    ring_nf
  · simp only [hFC, hHC, ContinuousMap.coe_mk]
    have h := levelMap_slide p q 0 0 t y
    rw [mul_zero, sub_zero] at h
    exact h

include hΦ in
omit [T2Space X] [CompactSpace X] in
/-- The glued surface of the disc is the level set. -/
theorem glued_discSurface_eq {h : knotExterior (cableTube τ p q (one_le_two.trans hq)) → Circle}
    (hX : ∀ m, h (fromCompanion _ m) = (Φ.symm m).1 ^ q)
    (hC : ∀ y, h (fromSpace hf hfτ _ hpq y) = levelMap p q p 1 y) :
    (discSurface hτ Φ hΦ).glued hf hfτ hq hpq = h ⁻¹' {newValue q 1} := by
  have hq0 : 0 < q := by omega
  set S := discSurface hτ Φ hΦ
  have hcopy : ∀ x j, S.copiesWidth q ((x, j), ⟨0, by simp⟩) =
      Φ (Circle.exp (π * copyHeight q (j : Fin q)), (Φ.symm x.1).2) := fun x j => by
    have hx : (Φ.symm (x : knotExterior τ)).1 = 1 := by
      obtain ⟨u, hu, e⟩ := x.2
      rw [← e, Φ.symm_apply_apply]
      exact hu
    show Φ (Circle.exp (π * (copyHeight q j + copyOrient 1 j * 0 / q)) * (Φ.symm x.1).1, _) = _
    rw [hx, mul_zero, zero_div, add_zero, mul_one]
  have hlev : ∀ y, y ∈ S.levelPart p q ↔ levelMap p q p 1 y = newValue q 1 := fun y => by
    rw [StraightSurface.mem_levelPart_iff]
    simp [S, discSurface]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ (⟨⟨x, j⟩, rfl⟩ | ⟨y, hy, rfl⟩)
    · show h (fromCompanion _ _) = _
      rw [hX, hcopy, Φ.symm_apply_apply, newValue, one_pow, one_mul, ← Circle.exp_natCast_mul,
        Circle.exp_eq_exp]
      refine ⟨(j : ℤ) - q, ?_⟩
      rw [copyHeight]
      have hq' : (q : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · show h _ = _
      rw [hC, (hlev y).1 hy]
  · rcases (range_union_range hf hfτ _ hpq).ge (mem_univ x) with ⟨m, rfl⟩ | ⟨y, rfl⟩
    · rw [mem_preimage, mem_singleton_iff, hX] at hx
      obtain ⟨j, hj⟩ := exists_copy_of_pow_eq hq0 hx
      refine Or.inl ⟨(⟨Φ (1, (Φ.symm m).2), _, rfl, rfl⟩, j), congrArg (fromCompanion _) ?_⟩
      rw [hcopy, Φ.symm_apply_apply, ← hj]
      exact Φ.apply_symm_apply m
    · exact Or.inr ⟨y, (hlev y).2 ((hC y).symm.trans hx), rfl⟩

variable [SecondCountableTopology X]

omit Φ hΦ in
include hpq in
/-- The exterior of the cable of an unknotted tube has a straight surface of slope `0`, injective
on fundamental groups and boundary injective, with one circle and Euler characteristic
`q - (q - 1) |p|`. -/
theorem exists_straightSurface_of_isUnknottedTube (hX : manifoldInterior 3 X = univ)
    (hU : IsUnknottedTube hτ) (hp : p ≠ 0) :
    ∃ S : StraightSurface (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq) 0,
      IsPi1Injective S.carrier ∧ S.IsBoundaryInjective ∧ S.numCircles = 1 ∧
        S.euler = q + |p| * (1 - q) := by
  obtain ⟨Φ, hΦ⟩ := hU
  obtain ⟨φ, h, hφ, hhX, hhC, hφC⟩ := exists_fibration hf hfτ hq hpq hτ Φ hΦ
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hrate : ((q * p : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (mul_ne_zero (by omega) hp)
  have hk : p - q * (0 : ℤ) ≠ 0 := by simpa using hp
  have key : ∀ b : ℤ, b = 0 → ∀ S : StraightSurface (isTube_cableTube hq1 hf hfτ hpq) b,
      (IsPi1Injective S.carrier ∧ S.IsBoundaryInjective ∧ S.numCircles = 1 ∧
        S.euler = q + |p| * (1 - q)) → ∃ S : StraightSurface (isTube_cableTube hq1 hf hfτ hpq) 0,
      IsPi1Injective S.carrier ∧ S.IsBoundaryInjective ∧ S.numCircles = 1 ∧
        S.euler = q + |p| * (1 - q) := by
    rintro b rfl S hS
    exact ⟨S, hS⟩
  set S := (discSurface hτ Φ hΦ).horizontal hf hfτ hq hpq hk hX
  have hS : S.carrier = h ⁻¹' {newValue q 1} := glued_discSurface_eq hf hfτ hq hpq hτ Φ hΦ hhX hhC
  refine key _ (by simp) S ⟨?_, ?_, rfl, ?_⟩
  · rw [hS]
    exact FlowLevel.isPi1Injective hrate hφ
  · intro x y α β hβ hαβ
    set T := range ((isTube_cableTube hq1 hf hfτ hpq).isTubeFamily.boundaryTorus ())
    have hT : ∀ t, ∀ z ∈ T, φ t z ∈ T := fun t z hz => by
      obtain ⟨w, rfl⟩ := hz
      obtain ⟨v, hv⟩ : (isTube_cableTube hq1 hf hfτ hpq).isTubeFamily.boundaryTorus () w ∈
          range (fromSpace hf hfτ hq1 hpq) := by
        refine ⟨⟨_, (collarPoint_mem (p := p) hq1 (w, ⟨0, by simp⟩)).1⟩,
          Subtype.ext ((Eq.trans ?_ (cableTube_apply hq1 hfτ _).symm).trans rfl)⟩
        simp [fromSpace, collarPoint, SolidTorus.boundaryMap]
      have hv' := (fromSpace_mem_boundaryTorus_iff hf hfτ hq hpq v).1 ⟨w, hv.symm⟩
      rw [← hv, hφC, fromSpace_mem_boundaryTorus_iff (hq := hq)]
      have h0 : slideWeight q v.1 = 0 := rise_of_le (by norm_num) (by
        have h3 := norm_le_norm_add_norm_sub' (orbitCoord p q v.1) 1
        rw [hv', norm_one] at h3
        rw [← norm_orbitCoord p]
        linarith)
      show ‖orbitCoord p q (slide p q 0 0 t v.1) - 1‖ = _
      rwa [slide_of_weight_eq_zero p q 0 0 t h0, orbitCoord_rotation]
    let i : C(S.carrier, h ⁻¹' {newValue q 1}) :=
      ⟨fun z => ⟨z.1, hS.le z.2⟩, continuous_subtype_val.subtype_mk _⟩
    let j : C(h ⁻¹' {newValue q 1}, S.carrier) :=
      ⟨fun z => ⟨z.1, hS.ge z.2⟩, continuous_subtype_val.subtype_mk _⟩
    obtain ⟨γ, hγ, hαγ⟩ := FlowLevel.exists_path_homotopic hrate hφ hT (a := i x) (b := i y)
      (α.map i.continuous) β hβ (by exact hαβ)
    exact ⟨γ.map j.continuous, hγ, hαγ.map j⟩
  · show (q : ℤ) * 1 + ((1 : ℕ) : ℤ) * (|p - q * 0| * (1 - q)) = _
    simp

end Canon.CableSurface

end
