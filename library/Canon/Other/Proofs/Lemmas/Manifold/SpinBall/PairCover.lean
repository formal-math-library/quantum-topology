import Canon.Other.Proofs.Lemmas.Manifold.ProjectiveSpaceThree
import Canon.Other.Proofs.Manifold.ManifoldSpinStructure
import Mathlib.Analysis.Quaternion

/-!
# The double cover of orthonormal pairs of imaginary quaternions

A unit quaternion `q` gives the pair `(q i q̄, q j q̄)`, and this is a double covering of the space
of orthonormal pairs of imaginary quaternions, that is of the rotation group of `ℝ³`. Its
monodromy is a homomorphism from the first homology of that space to `ℤ/2`, which is `1` on a
closed curve with a lift joining a point to its opposite.
-/

noncomputable section

open Metric Set Function Topology Quaternion
open scoped Quaternion RealInnerProductSpace

namespace Canon.SpinBall

open ProjectiveSpaceThree (Sign)

/-- The unit quaternions. -/
abbrev UnitQuaternion : Type := sphere (0 : ℍ[ℝ]) 1

/-- The quaternion `i`. -/
def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The real part of `i`. -/
@[simp] theorem re_qI : qI.re = 0 := rfl
/-- The first imaginary part of `i`. -/
@[simp] theorem imI_qI : qI.imI = 1 := rfl
/-- The second imaginary part of `i`. -/
@[simp] theorem imJ_qI : qI.imJ = 0 := rfl
/-- The third imaginary part of `i`. -/
@[simp] theorem imK_qI : qI.imK = 0 := rfl
/-- The real part of `j`. -/
@[simp] theorem re_qJ : qJ.re = 0 := rfl
/-- The first imaginary part of `j`. -/
@[simp] theorem imI_qJ : qJ.imI = 0 := rfl
/-- The second imaginary part of `j`. -/
@[simp] theorem imJ_qJ : qJ.imJ = 1 := rfl
/-- The third imaginary part of `j`. -/
@[simp] theorem imK_qJ : qJ.imK = 0 := rfl

/-- A pair of orthonormal imaginary quaternions. -/
def IsPair (p : ℍ[ℝ] × ℍ[ℝ]) : Prop :=
  p.1.re = 0 ∧ p.2.re = 0 ∧ normSq p.1 = 1 ∧ normSq p.2 = 1 ∧ (p.1 * star p.2).re = 0

/-- The space of orthonormal pairs of imaginary quaternions. -/
abbrev Pair : Type := {p : ℍ[ℝ] × ℍ[ℝ] // IsPair p}

/-- A unit quaternion has norm one. -/
theorem normSq_coe_unit (q : UnitQuaternion) : normSq (q : ℍ[ℝ]) = 1 := by
  rw [normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 q.2, mul_one]

/-- The conjugate of a unit quaternion is its right inverse. -/
theorem mul_star_unit (q : UnitQuaternion) : (q : ℍ[ℝ]) * star (q : ℍ[ℝ]) = 1 := by
  rw [self_mul_star, normSq_coe_unit, coe_one]

/-- The conjugate of a unit quaternion is its left inverse. -/
theorem star_mul_unit (q : UnitQuaternion) : star (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = 1 := by
  rw [star_mul_self, normSq_coe_unit, coe_one]

/-- The pair `(q i q̄, q j q̄)`. -/
def rawPair (q : ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] := (q * qI * star q, q * qJ * star q)

/-- The conjugates of `i` and `j` by a unit quaternion form a pair. -/
theorem isPair_rawPair (q : UnitQuaternion) : IsPair (rawPair q) := by
  have h := normSq_coe_unit q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [rawPair]; ring
  · simp [rawPair]; ring
  · rw [rawPair, map_mul, map_mul, normSq_star, h]
    simp [normSq_def']
  · rw [rawPair, map_mul, map_mul, normSq_star, h]
    simp [normSq_def']
  · simp [rawPair]; ring

/-- The double covering. -/
def pairMap (q : UnitQuaternion) : Pair := ⟨rawPair q, isPair_rawPair q⟩

/-- The covering map is continuous. -/
theorem continuous_pairMap : Continuous pairMap := by
  unfold pairMap rawPair
  fun_prop

/-- Two unit quaternions with the same pair agree up to sign. -/
theorem pairMap_eq_iff {q q' : UnitQuaternion} :
    pairMap q = pairMap q' ↔ q = q' ∨ q = -q' := by
  refine ⟨fun h => ?_, ?_⟩
  · set r : ℍ[ℝ] := star (q' : ℍ[ℝ]) * q with hr
    have hcomm : ∀ x : ℍ[ℝ], (q : ℍ[ℝ]) * x * star (q : ℍ[ℝ]) =
        (q' : ℍ[ℝ]) * x * star (q' : ℍ[ℝ]) → r * x = x * r := fun x hx => by
      calc r * x = star (q' : ℍ[ℝ]) * ((q : ℍ[ℝ]) * x * star (q : ℍ[ℝ])) * q := by
            rw [hr]; simp only [mul_assoc, star_mul_unit q, mul_one]
        _ = x * r := by
            rw [hx, hr]
            simp only [← mul_assoc, star_mul_unit q', one_mul]
    have hI := hcomm qI (congrArg (fun p : Pair => p.1.1) h)
    have hJ := hcomm qJ (congrArg (fun p : Pair => p.1.2) h)
    have h2 : r.imI = 0 ∧ r.imJ = 0 ∧ r.imK = 0 := by
      have a := congrArg (fun x : ℍ[ℝ] => x.imK) hI
      have b := congrArg (fun x : ℍ[ℝ] => x.imJ) hI
      have c := congrArg (fun x : ℍ[ℝ] => x.imK) hJ
      simp at a b c
      exact ⟨by linarith, by linarith, by linarith⟩
    have hn : normSq r = 1 := by
      rw [hr, map_mul, normSq_star, normSq_coe_unit, normSq_coe_unit, mul_one]
    rw [normSq_def', h2.1, h2.2.1, h2.2.2] at hn
    have hq : (q : ℍ[ℝ]) = q' * r := by rw [hr, ← mul_assoc, mul_star_unit, one_mul]
    rcases mul_self_eq_one_iff.1 (show r.re * r.re = 1 by linarith) with h1 | h1
    · left
      refine Subtype.ext ?_
      rw [hq, show r = 1 by ext <;> simp [h1, h2.1, h2.2.1, h2.2.2], mul_one]
    · right
      refine Subtype.ext ?_
      rw [hq, show r = -1 by ext <;> simp [h1, h2.1, h2.2.1, h2.2.2], mul_neg, mul_one]
      rfl
  · rintro (rfl | rfl)
    · rfl
    · refine Subtype.ext ?_
      simp [pairMap, rawPair]

/-- A unit quaternion turning one unit imaginary quaternion to another one and commuting with
every quaternion that anticommutes with both. -/
theorem exists_turn {u v w : ℍ[ℝ]} (hu : u * u = -1) (hv : v * v = -1) (hw : w * w = -1)
    (hwu : w * u = -(u * w)) :
    ∃ q : UnitQuaternion, (q : ℍ[ℝ]) * u * star (q : ℍ[ℝ]) = v ∧
      ∀ x : ℍ[ℝ], (x * u = -(u * x) → x * v = -(v * x) → x * w = w * x →
        (q : ℍ[ℝ]) * x = x * q) := by
  have key : ∀ q₀ : ℍ[ℝ], q₀ ≠ 0 → q₀ * u = v * q₀ →
      ∃ q : UnitQuaternion, (q : ℍ[ℝ]) = ‖q₀‖⁻¹ • q₀ ∧ (q : ℍ[ℝ]) * u * star (q : ℍ[ℝ]) = v :=
    fun q₀ h0 hq => by
      refine ⟨⟨‖q₀‖⁻¹ • q₀, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h0)⟩, rfl, ?_⟩
      show (‖q₀‖⁻¹ • q₀) * u * star (‖q₀‖⁻¹ • q₀) = v
      rw [smul_mul_assoc, hq, ← mul_smul_comm, mul_assoc,
        mul_star_unit ⟨‖q₀‖⁻¹ • q₀, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h0)⟩, mul_one]
  by_cases h : v = -u
  · subst h
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
    obtain ⟨q, hq, hq'⟩ := key w hw0 (by rw [hwu, neg_mul])
    refine ⟨q, hq', fun x _ _ hx => ?_⟩
    rw [hq, smul_mul_assoc, mul_smul_comm, hx]
  · have h0 : 1 - v * u ≠ 0 := fun h0 => h <| by
      have e : v * u * u = 1 * u := by rw [sub_eq_zero.1 h0]
      rw [mul_assoc, hu, one_mul, mul_neg, mul_one] at e
      rw [← e, neg_neg]
    obtain ⟨q, hq, hq'⟩ := key (1 - v * u) h0 (by
      rw [sub_mul, mul_sub, mul_assoc v u u, hu, ← mul_assoc v v u, hv]
      simp only [one_mul, mul_one, mul_neg, neg_mul, sub_neg_eq_add]
      abel)
    refine ⟨q, hq', fun x hxu hxv _ => ?_⟩
    rw [hq, smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, hxv, neg_mul, mul_assoc v x u, hxu,
      mul_neg, neg_neg, ← mul_assoc]

/-- An imaginary unit squares to `-1`. -/
theorem mul_self_of_re_eq_zero {u : ℍ[ℝ]} (h : u.re = 0) (hn : normSq u = 1) : u * u = -1 := by
  have : star u = -u := by ext <;> simp [h]
  have e := self_mul_star u
  rw [this, hn, coe_one, mul_neg] at e
  rw [← e, neg_neg]

/-- Orthogonal imaginary quaternions anticommute. -/
theorem anticommute {u v : ℍ[ℝ]} (hu : u.re = 0) (hv : v.re = 0) (h : (u * star v).re = 0) :
    u * v = -(v * u) := by
  simp at h
  ext <;> simp [hu, hv]
  · rw [hu, hv] at h; linarith
  all_goals ring

/-- Every pair comes from a unit quaternion. -/
theorem surjective_pairMap : Surjective pairMap := by
  rintro ⟨⟨a, b⟩, ha, hb, hna, hnb, hab⟩
  have hI : qI * qI = -1 := mul_self_of_re_eq_zero rfl (by simp [normSq_def'])
  have hJ : qJ * qJ = -1 := mul_self_of_re_eq_zero rfl (by simp [normSq_def'])
  have hA : a * a = -1 := mul_self_of_re_eq_zero ha hna
  have hB : b * b = -1 := mul_self_of_re_eq_zero hb hnb
  obtain ⟨q₁, hq₁, -⟩ := exists_turn hI hA hJ (by ext <;> simp)
  obtain ⟨hre₁, hre₂, hn₁, hn₂, h₁₂⟩ := isPair_rawPair q₁
  simp only [rawPair] at hre₁ hre₂ hn₁ hn₂ h₁₂
  set u := (q₁ : ℍ[ℝ]) * qJ * star (q₁ : ℍ[ℝ]) with hu
  have hU : u * u = -1 := mul_self_of_re_eq_zero hre₂ hn₂
  rw [hq₁] at h₁₂
  have hau : a * u = -(u * a) := anticommute ha hre₂ h₁₂
  obtain ⟨q₂, hq₂, hcomm⟩ := exists_turn hU hB hA hau
  have hc : (q₂ : ℍ[ℝ]) * a = a * q₂ := hcomm a hau (anticommute ha hb hab) rfl
  refine ⟨⟨q₂ * q₁, mem_sphere_zero_iff_norm.2 (by
    rw [norm_mul, mem_sphere_zero_iff_norm.1 q₁.2, mem_sphere_zero_iff_norm.1 q₂.2, mul_one])⟩,
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · show (q₂ : ℍ[ℝ]) * q₁ * qI * star ((q₂ : ℍ[ℝ]) * q₁) = a
    rw [star_mul, ← mul_assoc, mul_assoc (q₂ : ℍ[ℝ]), mul_assoc (q₂ : ℍ[ℝ]), hq₁, hc, mul_assoc,
      mul_star_unit, mul_one]
  · show (q₂ : ℍ[ℝ]) * q₁ * qJ * star ((q₂ : ℍ[ℝ]) * q₁) = b
    rw [star_mul, ← mul_assoc, mul_assoc (q₂ : ℍ[ℝ]), mul_assoc (q₂ : ℍ[ℝ]), ← hu, hq₂]

instance : IsCancelSMul Sign UnitQuaternion :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun (g : Sign) (x : UnitQuaternion) h => by
    rcases ProjectiveSpaceThree.eq_one_or_eq_neg_one g with rfl | rfl
    · rfl
    · refine absurd ?_ (ne_neg_of_mem_sphere ℝ one_ne_zero x)
      have e : (-1 : Sign) • x = -x := Subtype.ext (neg_one_smul ℝ (x : ℍ[ℝ]))
      exact h.symm.trans e

/-- The fibres are the orbits of the signs. -/
theorem pairMap_eq_iff_mem_orbit {q q' : UnitQuaternion} :
    pairMap q = pairMap q' ↔ q ∈ MulAction.orbit Sign q' := by
  rw [pairMap_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · exact MulAction.mem_orbit_self (M := Sign) _
    · have e : (-1 : Sign) • q' = -q' := Subtype.ext (neg_one_smul ℝ (q' : ℍ[ℝ]))
      exact ⟨(-1 : Sign), e⟩
  · rintro ⟨g, rfl⟩
    rcases ProjectiveSpaceThree.eq_one_or_eq_neg_one g with rfl | rfl
    · exact Or.inl (one_smul _ q')
    · exact Or.inr (Subtype.ext (neg_one_smul ℝ (q' : ℍ[ℝ])))

/-- The pairs are covered twice by the unit quaternions. -/
theorem isQuotientCoveringMap_pairMap : IsQuotientCoveringMap pairMap Sign :=
  (continuous_pairMap.isClosedMap.isQuotientMap continuous_pairMap
    surjective_pairMap).isQuotientCoveringMap_of_properlyDiscontinuousSMul pairMap_eq_iff_mem_orbit

instance : PathConnectedSpace UnitQuaternion :=
  isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_sphere (by
    rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]; norm_num) _ zero_le_one

instance : PathConnectedSpace Pair :=
  surjective_pairMap.pathConnectedSpace continuous_pairMap

/-- The sign of a deck transformation, in `ℤ/2`. -/
def deckBit : Sign →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (if g = 1 then 0 else 1)
  map_one' := by simp
  map_mul' g h := by
    have hne : (-1 : Sign) ≠ 1 := fun h => by
      have := congrArg Subtype.val h
      norm_num at this
    rcases ProjectiveSpaceThree.eq_one_or_eq_neg_one g with rfl | rfl <;>
      rcases ProjectiveSpaceThree.eq_one_or_eq_neg_one h with rfl | rfl <;>
      simp [hne, neg_one_mul, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (by decide : (0 : ZMod 2) = 1 + 1)

/-- The base point `(i, j)`. -/
def basePair : Pair := pairMap ⟨1, by simp⟩

/-- A point over the base point. -/
def baseLift : pairMap ⁻¹' {basePair} := ⟨⟨1, by simp⟩, rfl⟩

/-- The monodromy of the double cover on loops at the base point. -/
def loopParity : FundamentalGroup Pair basePair →* Multiplicative (ZMod 2) :=
  deckBit.comp <| MulOpposite.opMulEquiv.symm.toMonoidHom.comp <|
    isQuotientCoveringMap_pairMap.fundamentalGroupToMulOpposite baseLift

/-- The monodromy of the double cover on the first homology. -/
def parity : singularHomology 1 Pair →+ ZMod 2 :=
  (MonoidHom.toAdditiveLeft (Abelianization.lift loopParity)).comp
    ((Hurewicz.hurewiczIso basePair).inv.hom.toAddMonoidHom)

/-- A closed curve with a lift joining a point to its opposite is odd. -/
theorem parity_eq_one (δ : C(Circle, Pair)) (L : C(unitInterval, UnitQuaternion))
    (hL : ∀ t, pairMap (L t) = δ (Canon.circlePath t)) (h1 : L 1 = -L 0) :
    parity (closedCurveClass δ) = 1 := by
  let cov := isQuotientCoveringMap_pairMap.isCoveringMap
  let ℓ : Path (δ 1) (δ 1) := Canon.circlePath.map δ.continuous
  let p := PathConnectedSpace.somePath basePair (δ 1)
  have e1 := congrArg (fun g => g.hom (abelianizedClass (curveClass δ)))
    (Hurewicz.toHomology_ι (δ 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
  have e2 : (Hurewicz.hurewiczIso basePair).inv.hom (closedCurveClass δ) =
      Hurewicz.closeUp basePair (Path.Homotopic.Quotient.mk ℓ) := by
    show (Hurewicz.fromOpcyclesHom basePair).hom (((singularChainComplex Pair).homologyι 1).hom
      ((Hurewicz.toHomology (δ 1)).hom (abelianizedClass (curveClass δ)))) = _
    rw [e1]
    show (Hurewicz.fromOpcyclesHom basePair).hom
      (Hurewicz.class' (Hurewicz.pathSimplex ℓ)) = _
    rw [Hurewicz.fromOpcyclesHom_class', Hurewicz.fromChains_chain, ← Hurewicz.closeUpMap_path]
    congr 1
  have hsrc : ∀ e : pairMap ⁻¹' {δ 1}, (e : UnitQuaternion) = L 0 ∨ (e : UnitQuaternion) = -L 0 :=
    fun e => pairMap_eq_iff.1 (e.2.trans ((hL 0).trans ℓ.source).symm)
  have hne : ∀ e : pairMap ⁻¹' {δ 1}, cov.monodromy (.mk ℓ) e ≠ e := by
    intro e hcon
    have hflip : ∀ q : UnitQuaternion, -q ≠ q := fun q h =>
      ne_neg_of_mem_sphere ℝ one_ne_zero q h.symm
    have he : ℓ 0 = pairMap e := ℓ.source.trans e.2.symm
    have hval : cov.liftPath ℓ.toContinuousMap e he 1 = (e : UnitQuaternion) :=
      congrArg Subtype.val hcon
    have hneg : Continuous fun q : UnitQuaternion => -q :=
      (continuous_subtype_val.neg).subtype_mk _
    rcases hsrc e with h | h
    · have := (cov.eq_liftPath_iff' he).2 (⟨funext hL, h.symm⟩ :
        pairMap ∘ L = ℓ.toContinuousMap ∧ L 0 = (e : UnitQuaternion))
      rw [← this, h1, h] at hval
      exact hflip _ hval
    · let L' : C(unitInterval, UnitQuaternion) := ⟨fun t => -L t, hneg.comp L.continuous⟩
      have := (cov.eq_liftPath_iff' he).2 (⟨funext fun t =>
          (pairMap_eq_iff.2 (Or.inr rfl)).trans (hL t), h.symm⟩ :
        pairMap ∘ L' = ℓ.toContinuousMap ∧ L' 0 = (e : UnitQuaternion))
      rw [← this, h] at hval
      rw [show L' 1 = -L 1 from rfl, h1, neg_neg] at hval
      exact hflip _ hval.symm
  show Multiplicative.toAdd ((Abelianization.lift loopParity)
    (Additive.toMul ((Hurewicz.hurewiczIso basePair).inv.hom (closedCurveClass δ)))) = 1
  rw [e2]
  show Multiplicative.toAdd (loopParity (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk p).trans ((Path.Homotopic.Quotient.mk ℓ).trans
      (Path.Homotopic.Quotient.mk p).symm)))) = 1
  set g : FundamentalGroup Pair basePair := FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk p).trans ((Path.Homotopic.Quotient.mk ℓ).trans
      (Path.Homotopic.Quotient.mk p).symm)) with hg
  have hmove : cov.monodromy g baseLift ≠ baseLift := by
    intro hm
    rw [hg] at hm
    erw [cov.monodromy_trans_apply, cov.monodromy_trans_apply] at hm
    refine hne (cov.monodromy (.mk p) baseLift)
      ((cov.monodromy_bijective (Path.Homotopic.Quotient.mk p).symm).1 (hm.trans ?_))
    rw [← cov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_symm p),
      Path.Homotopic.Quotient.mk_refl, cov.monodromy_refl, id_eq]
  have hD : MulOpposite.unop
      (isQuotientCoveringMap_pairMap.fundamentalGroupToMulOpposite baseLift g) ≠ 1 := fun h => by
    refine hmove (isQuotientCoveringMap_pairMap.fundamentalGroupToMulOpposite_eq_one_iff.1 ?_)
    exact MulOpposite.unop_injective (h.trans MulOpposite.unop_one.symm)
  show Multiplicative.toAdd (deckBit (MulOpposite.unop
    (isQuotientCoveringMap_pairMap.fundamentalGroupToMulOpposite baseLift g))) = 1
  simp [deckBit, hD]

end Canon.SpinBall

end
