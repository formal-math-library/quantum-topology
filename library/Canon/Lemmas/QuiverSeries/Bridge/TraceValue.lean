/-
The cable value of a closed braid from the value of a plat with the same word up to curls.
-/
import Canon.Lemmas.QuiverSeries.Bridge.CurlScalar
import Canon.Lemmas.QuiverSeries.Bridge.PlatValue
import Canon.Lemmas.QuiverSeries.RibbonSkein.PartialTrace
import Canon.Lemmas.QuiverSeries.RibbonSkein.WebClosure
import Canon.Lemmas.QuiverSeries.SkeinModel.CableValue
import Canon.Lemmas.QuiverSeries.SkeinModel.SatelliteValue

/-!
# The value of the cable with symmetrisers from a word of slabs

Let a closed word of slabs agree up to `e` curls with the word of the plat of a braid word `w`,
and let its value in a Hecke ribbon category at the symmetric power of `r` strands be `z` times
the dimension of this power.  Then the value of the cable of `w` with one symmetriser on every
cycle is the product of `z`, the `e`-th power of the twist factor and the closure factor of `r`
strands.

## Main results

* `QuiverSeries.RibbonSkein.IsHeckeObject.apply_ribbonDim`: the dimension of a symmetric power.
* `QuiverSeries.rowCableTrace_eq_ribbonTrace`: the value of the cable as a trace.
* `QuiverSeries.rowCableTrace_eq_mul`: the value of the cable from a word of slabs.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
  Kontsevich.Plat
open QuiverSeries.RibbonSkein QuiverSeries.SkeinModel BraidRep

noncomputable section

namespace QuiverSeries

universe w v u

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [Linear K C] [MonoidalLinear K C] {θ : 𝟭 C ≅ 𝟭 C} {X : C}

section Dim

variable {q a : K} (hX : IsHeckeObject θ X q a)
include hX

/-- The dimension of a symmetric power is the closure factor of its strands. -/
theorem _root_.QuiverSeries.RibbonSkein.IsHeckeObject.apply_ribbonDim
    (ε : (𝟙_ C ⟶ 𝟙_ C) →ₗ[K] K) (hε : ε (𝟙 (𝟙_ C)) = 1)
    {r : ℕ} (V : SymPowerData X q r) :
    ε (TensorCat.ribbonDim θ V.obj) = symTrace q a 0 r := by
  have h : TensorCat.ribbonDim θ V.obj = symTrace q a 0 r • 𝟙 (𝟙_ C) := by
    have hpt : ∀ f, @Pivotal.rightPartialTrace C _ _ (tensorPow X r) (tensorPow X r)ᘁ _
        (TensorCat.twistedPairing θ _) (tensorPow X 0) (tensorPow X 0) f =
          ribbonPartialTrace θ (tensorPow X r) f := fun _ => rfl
    rw [TensorCat.ribbonDim, ← V.incl_proj, TensorCat.ribbonTrace_comm, V.proj_incl,
      ← TensorCat.ribbonTrace_conj θ (RibbonSkein.powSplit X (Nat.zero_add r)).symm]
    refine (TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace hX.isRibbon.1 _).trans ?_
    rw [hpt]
    refine (congrArg _ (ribbonPartialTrace_symPow hX (Nat.zero_add r))).trans ?_
    refine (TensorCat.ribbonTrace_smul θ _ _).trans ?_
    exact congrArg _ (ribbonTrace_unit hX.isRibbon _)
  rw [h, map_smul, hε, smul_eq_mul, mul_one]

end Dim

variable [IsIdempotentComplete C] {q a : Kˣ} (hX : IsHeckeObject θ X (q : K) (a : K))

include hX in
/-- The value of the cable with symmetrisers is the trace of the braid on the symmetric powers;
in particular it does not depend on the strands chosen on the cycles. -/
theorem rowCableTrace_eq_ribbonTrace (ha : (a : K) ^ 2 ≠ 1) (ε : (𝟙_ C ⟶ 𝟙_ C) →ₗ[K] K)
    (hε : ε (𝟙 (𝟙_ C)) = 1) {k : ℕ} {r : ℕ} (V : SymPowerData X (q : K) r)
    (w : List (Fin (k - 1) × Bool)) {p : ℕ} {f : Fin p → Fin k}
    (hf : ∀ j, ∃! c, (Braid.strandPerm w).SameCycle (f c) j) :
    rowCableTrace a⁻¹ q r w f =
      ε (TensorCat.ribbonTrace θ (rep V.obj k (Braid.BraidGroup.mk k (FreeGroup.mk w))).hom) := by
  have hcirc : TensorCat.ribbonDim θ X = Homfly.circleValue a⁻¹ q • 𝟙 (𝟙_ C) := by
    rw [hX.loop, Homfly.circleValue, Units.val_inv_eq_inv_val, inv_inv]
  have hc0 : Homfly.circleValue a⁻¹ q ≠ 0 := by
    rw [Homfly.circleValue, Units.val_inv_eq_inv_val, inv_inv]
    refine div_ne_zero (fun h => ha ?_) fun h => hX.q_pow_ne_one 2 two_pos ?_
    · rw [pow_two]
      nth_rewrite 1 [sub_eq_zero.1 h]
      exact inv_mul_cancel₀ a.ne_zero
    · rw [pow_two]
      nth_rewrite 1 [sub_eq_zero.1 h]
      exact inv_mul_cancel₀ q.ne_zero
  exact (ribbonTrace_rep_retract hX.skein hX.isRibbon.1 hX.twist hcirc hc0 ε hε V.incl V.proj
    V.incl_proj (V.proj_incl.trans (repSkein_rowSym q hX.skein r).symm)
    (rowSym_mul_self q (fun n hn => hX.sq_pow_ne_one n hn) r) w hf (by simp [mul_comm])).symm

/-- **The value of the cable from a word of slabs.** -/
theorem rowCableTrace_eq_mul (ha : (a : K) ^ 2 ≠ 1) (ε : (𝟙_ C ⟶ 𝟙_ C) →ₗ[K] K)
    (hε : ε (𝟙 (𝟙_ C)) = 1) {k : ℕ} {w : List (Fin (k - 1) × Bool)}
    {W : List (Slab RibbonCat.sig)} {e : ℤ} (hcurl : CurlEq (platSlabs (platWord w.reverse)) W e)
    {p : ℕ} {f : Fin p → Fin k} (hf : ∀ j, ∃! c, (Braid.strandPerm w).SameCycle (f c) j) {r : ℕ}
    {z : K} (hz : ∀ V : SymPowerData X (q : K) r,
      (eval hX.isRibbon V.obj).map (ofWord W hcurl.isPath.2) =
        z • TensorCat.ribbonDim θ V.obj) :
    rowCableTrace a⁻¹ q r w f =
      twistFactor (q : K) (a : K) r ^ e * z * symTrace (q : K) (a : K) 0 r := by
  obtain ⟨V⟩ := hX.nonempty_symPowerData r
  set κ := twistFactor (q : K) (a : K) r with hκ
  have htw : ∀ s, θ.hom.app ((eval hX.isRibbon V.obj).obj (pt s)) = κ • 𝟙 _ := fun s => by
    show θ.hom.app (valuationObj V.obj s ⊗ 𝟙_ C) = _
    rw [app_tensorUnit_eq_whiskerRight]
    have hs : θ.hom.app (valuationObj V.obj s) = κ • 𝟙 _ := by
      cases s
      · exact hX.twist_dual V
      · exact hX.twist_obj V
    rw [hs, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
    rfl
  rw [rowCableTrace_eq_ribbonTrace hX ha ε hε V w hf,
    ← eval_platSlabs_platWord θ V.obj hX.isRibbon w hcurl.isPath.1,
    hcurl.eval_eq hX.isRibbon V.obj (hX.twistFactor_ne_zero r) htw _ hcurl.isPath.2, hz]
  exact ((ε.map_smul _ _).trans (congrArg _ ((ε.map_smul _ _).trans
    (congrArg _ (hX.apply_ribbonDim ε hε V))))).trans (by rw [smul_eq_mul, smul_eq_mul, mul_assoc])

end QuiverSeries
