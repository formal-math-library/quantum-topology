import Canon.Lemmas.MainEquivalence.Irregular.Proofs.RelativeJets
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopVariations

/-!
# Covectors and fields on jets

A bundle with the jet of its section on the disc is changed by a loop.  A field on the jets, which
moves the section by `1 + ε v t ^ i`, then moves the loop.  The values of covectors of the changed
bundle along it are those of their linear form at the conjugate of `v t ^ i`.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_jetLoop_mul`: the loop.
* `SatakeTheory.MainEquivalence.exists_hom_loopForm`: the values of covectors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry.ClassicalPrestack
  HopfAlgebra LanglandsStatement SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)
open scoped LaurentSeries PowerSeries

namespace HopfAlgebra

variable {k H : Type u} {S R : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {e : S} (he : e * e = 0)

/-- A point changed by `1 + e r v`, for a vector `v` over the ground field. -/
theorem toAlgHom_mul_firstOrderPoint (g : Points k H S) (r : R) (v : PointDerivation k H) (a : H) :
    (g * firstOrderPoint f he (r • tangentBaseChange (Algebra.ofId k R) (toTangent v))).toAlgHom a =
      g.toAlgHom a + g.toAlgHom (PointDerivation.leftInvariant v a) * (f r * e) := by
  refine (AlgHom.convMul_apply (g : WithConv (H →ₐ[k] S)) _ a).trans ?_
  have h : g.toAlgHom a = g.toAlgHom (TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H
      (Coalgebra.comul (R := k) a))) := by simp
  rw [PointDerivation.leftInvariant_apply, h]
  induction Coalgebra.comul (R := k) a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; ring
  | tmul x y =>
    refine (Algebra.TensorProduct.lift_tmul _ _ _ x y).trans
      ((congrArg (g.toAlgHom x * ·) (toAlgHom_firstOrderPoint f he _ y)).trans ?_)
    have h' : f ((r • tangentBaseChange (Algebra.ofId k R) (toTangent v) :
        tangentSpace k H R).1 y) = f r * algebraMap k S (PointDerivation.toForm k H v y) :=
      (map_mul f _ _).trans (congrArg (f r * ·) (f.commutes _))
    rw [h', LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
    ring

end HopfAlgebra

namespace SatakeTheory.MainEquivalence

section Arcs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {K : Type u} [Field K]
  [Algebra k K] {m : ℕ} {φ : JetAlgebra k H m →ₐ[k] K} {ψ : JetAlgebra k H m →ₐ[k] DualNumber K}
  {v : PointDerivation k H} {i : ℕ}

/-- The vectors `v t ^ i` are integral. -/
theorem loopVector_eq_integral (v : PointDerivation k H) (i : ℕ) : loopVector K v i =
    integral ((PowerSeries.X ^ i : K⟦X⟧) • tangentBaseChange (Algebra.ofId k K⟦X⟧) (toTangent v)) :=
  ((integral_smul_ofId _ _).trans (by simp [loopVector])).symm

variable [Algebra.FormallySmooth k H]
  (h₁ : ∀ a, ∀ n < m, (ψ (JetAlgebra.coordinate a n)).fst = φ (JetAlgebra.coordinate a n))
  (h₂ : ∀ a, ∀ n < m, (ψ (JetAlgebra.coordinate a n)).snd = if i ≤ n then
    φ (JetAlgebra.coordinate (PointDerivation.leftInvariant v a) (n - i)) else 0)

include h₁ h₂

/-- An arc with a moved jet is the product with `1 + ε v t ^ i`, to the order of the jet. -/
theorem truncateArc_jetArc :
    truncateArc H (dualNumbers (CommAlgCat.of k K)) m (jetArc ψ) =
      truncateArc H (dualNumbers (CommAlgCat.of k K)) m
        (pointsMap k H (PowerSeries.mapAlgHom (toDualNumbers (CommAlgCat.of k K)).hom) (jetArc φ) *
          tangentArc (A := CommAlgCat.of k K) ((PowerSeries.X ^ i : K⟦X⟧) •
            tangentBaseChange (Algebra.ofId k K⟦X⟧) (toTangent v))) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun a => TruncatedDisc.ext_coeff fun n hn => ?_)
  refine (TruncatedDisc.coeff_ofSeries hn _).trans (Eq.trans ?_
    (TruncatedDisc.coeff_ofSeries hn _).symm)
  refine (coeff_jetArc ψ a hn).trans (Eq.trans ?_ (congrArg (PowerSeries.coeff n)
    (toAlgHom_mul_firstOrderPoint _ _ _ _ v a)).symm)
  have hc (b : H) (l : ℕ) (hl : l < m) : PowerSeries.coeff l ((pointsMap k H
      (PowerSeries.mapAlgHom (toDualNumbers (CommAlgCat.of k K)).hom) (jetArc φ)).toAlgHom b) =
        (TrivSqZeroExt.inl (φ (JetAlgebra.coordinate b l)) : DualNumber K) :=
    (PowerSeries.coeff_map (toDualNumbers (CommAlgCat.of k K)).hom.toRingHom l _).trans
      (congrArg (toDualNumbers (CommAlgCat.of k K)).hom (coeff_jetArc φ b hl))
  have hX : PowerSeries.mapAlgHom (toDualNumbers (CommAlgCat.of k K)).hom
      (PowerSeries.X ^ i : K⟦X⟧) = PowerSeries.X ^ i := by
    rw [map_pow]
    exact congrArg (· ^ i) (PowerSeries.map_X _)
  rw [map_add, hc a n hn, hX, ← mul_assoc, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow']
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [h₁ a n hn]
    split_ifs <;> simp
  · rw [h₂ a n hn]
    split_ifs with h
    · rw [hc _ _ (by omega)]
      simp
    · simp

/-- An arc with a moved jet, conjugated by a loop: the loop `1 + ε v t ^ i` and an arc. -/
theorem exists_tangentLoop_mul {ρ : MatrixRealisation k H} {N : ℕ}
    {g : LoopGroup k H (CommAlgCat.of k K)} (hg : HasLevel ρ N g) (hm : 2 * N ≤ m) :
    ∃ b : ArcGroup k H (dualNumbers (CommAlgCat.of k K)),
      ArcGroup.toLoopGroup k H (dualNumbers (CommAlgCat.of k K)) (jetArc ψ) *
          pointsMap k H (mapCoeffAlgHom (toDualNumbers (CommAlgCat.of k K)).hom) g =
        pointsMap k H (mapCoeffAlgHom (toDualNumbers (CommAlgCat.of k K)).hom)
          (ArcGroup.toLoopGroup k H K (jetArc φ) * g) *
            (tangentLoop (tangentAdjoint g⁻¹ (loopVector K v i)) *
              ArcGroup.toLoopGroup k H (dualNumbers (CommAlgCat.of k K)) b) := by
  let a := pointsMap k H (PowerSeries.mapAlgHom (toDualNumbers (CommAlgCat.of k K)).hom)
    (jetArc φ) * tangentArc (A := CommAlgCat.of k K) ((PowerSeries.X ^ i : K⟦X⟧) •
      tangentBaseChange (Algebra.ofId k K⟦X⟧) (toTangent v))
  have h : truncateArc H (dualNumbers (CommAlgCat.of k K)) m (a⁻¹ * jetArc ψ) = 1 := by
    rw [map_mul, map_inv, truncateArc_jetArc h₁ h₂, inv_mul_cancel]
  have hg' := hg.map (toDualNumbers (CommAlgCat.of k K)).hom
  obtain ⟨b, hb⟩ := HasLevel.conj_mem_range (g := (pointsMap k H
    (mapCoeffAlgHom (toDualNumbers (CommAlgCat.of k K)).hom) g)⁻¹)
      ⟨hg'.2, by rw [inv_inv]; exact hg'.1⟩ hm h
  refine ⟨b, ?_⟩
  rw [hb, tangentLoop_tangentAdjoint, loopVector_eq_integral, tangentLoop_integral, map_mul,
    map_mul]
  have e : pointsMap k H (mapCoeffAlgHom (toDualNumbers (CommAlgCat.of k K)).hom)
      (ArcGroup.toLoopGroup k H K (jetArc φ)) = ArcGroup.toLoopGroup k H _ (pointsMap k H
        (PowerSeries.mapAlgHom (toDualNumbers (CommAlgCat.of k K)).hom) (jetArc φ)) :=
    loopGroupFunctor_map_toLoopGroup k H _ _
  rw [e]
  simp only [a, map_mul, map_inv]
  group

end Arcs

section Loops

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : CommAlgCat.{u} k}
  {m : ℕ} {B C : CommAlgCat.{u} k} {ρ : MatrixRealisation k H} {N₀ : ℕ} {g : LoopGroup k H B}
  (hg : HasLevel ρ N₀ g) (hm : 2 * N₀ ≤ m) (r : B ⟶ C) (s : jetBase H R m ⟶ C) {K : Type u}
  [Field K] [Algebra k K] {κ : C ⟶ .of k K} {δ : C ⟶ dualNumbers (.of k K)}
  (hδ : δ ≫ ofDualNumbers (.of k K) = κ) (hr : r ≫ δ = (r ≫ κ) ≫ toDualNumbers (.of k K))
  {v : PointDerivation k H} {i : ℕ}
  (hs : ∀ p a, ∀ n < m, (δ.hom (s.hom (jetCoordinate p n a)) : DualNumber K).snd =
    if i ≤ n then (s ≫ κ).hom (jetCoordinate p (n - i) (PointDerivation.leftInvariant v a)) else 0)

include hδ hs

/-- Fields on jets are constant on the base. -/
theorem ofBase_comp_of_jetField (hm0 : m ≠ 0) :
    (ofBase H R m ≫ s) ≫ δ = ((ofBase H R m ≫ s) ≫ κ) ≫ toDualNumbers (.of k K) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun p => TrivSqZeroExt.ext ?_ ?_)
  · exact congrArg (fun z : C ⟶ .of k K => z.hom (s.hom ((ofBase H R m).hom p))) hδ
  · have h₁ := hs p 1 0 (Nat.pos_of_ne_zero hm0)
    have h₂ : jetCoordinate (m := m) p 0 (1 : H) = (ofBase H R m).hom p := by
      rw [jetCoordinate, LinearMap.coe_mk, AddHom.coe_mk,
        JetAlgebra.coordinate_one (Nat.pos_of_ne_zero hm0), if_pos rfl, map_one, mul_one]
    rw [h₂, Derivation.map_one_eq_zero, map_zero, map_zero, ite_self] at h₁
    exact h₁

include hg hm hr

/-- **The variation of the loop of a jet** along a field on jets. -/
theorem exists_map_jetLoop_mul [Algebra.Smooth k H] :
    ∃ b : ArcGroup k H (dualNumbers (.of k K)),
      pointsMap k H (mapCoeffAlgHom δ.hom) (jetLoop s * pointsMap k H (mapCoeffAlgHom r.hom) g) =
        pointsMap k H (mapCoeffAlgHom (toDualNumbers (.of k K)).hom)
          (jetLoop (s ≫ κ) * pointsMap k H (mapCoeffAlgHom (r ≫ κ).hom) g) *
            (tangentLoop (tangentAdjoint (pointsMap k H (mapCoeffAlgHom (r ≫ κ).hom) g)⁻¹
              (loopVector K v i)) * ArcGroup.toLoopGroup k H (dualNumbers (.of k K)) b) := by
  obtain ⟨b, hb⟩ := exists_tangentLoop_mul (K := K) (v := v) (i := i)
    (φ := (s ≫ κ).hom.comp (ofJets H R m)) (ψ := (s ≫ δ).hom.comp (ofJets H R m))
    (fun a n _ => by
      rw [← hδ]
      rfl) (fun a n hn => by
      have h (a : H) (n : ℕ) : jetCoordinate (m := m) (1 : R) n a =
        ofJets H R m (JetAlgebra.coordinate a n) := by simp [jetCoordinate]
      have := hs 1 a n hn
      rw [h, h] at this
      exact this) (hg.map (r ≫ κ).hom) hm
  refine ⟨b, Eq.trans ?_ hb⟩
  rw [map_mul, map_jetLoop]
  exact congrArg (jetLoop (s ≫ δ) * ·)
    (congrArg (fun u : B ⟶ dualNumbers (.of k K) => pointsMap k H (mapCoeffAlgHom u.hom) g) hr)

end Loops

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P : OffPoint (hopfGroup k H) (pointCover ht)} {m : ℕ}
  {B C : CommAlgCat.{u} k} {ρ : MatrixRealisation k H} {N₀ : ℕ} {g : LoopGroup k H B}
  (hg : HasLevel ρ N₀ g) (hm : 2 * N₀ ≤ m) (r : B ⟶ C) (s : jetBase H P.algebra m ⟶ C)
  {f : P.algebra ⟶ C} (hf : ofBase H P.algebra m ≫ s = f) {l : LoopGroup k H C}
  (hl : jetLoop s * pointsMap k H (mapCoeffAlgHom r.hom) g = l) {K : Type u} [Field K] [Algebra k K]

include hg hm hf hl in
/-- **Covectors on a bundle with the jet of its section, changed by a loop**: their values along the
fields on jets. -/
theorem exists_hom_loopForm (hm0 : m ≠ 0) {γ : LoopGroup k H K}
    {z : jetBase H P.algebra m ⟶ .of k K} (E : Glueing ((P.push f).move (loopSection k H C l)))
    (M : Glueing ((P.push (ofBase H P.algebra m ≫ z)).move (loopSection k H (.of k K)
      (jetLoop z * γ)))) (κ : C ⟶ .of k K) (hz : s ≫ κ = z) (e : ArcGroup k H K)
    (he : pointsMap k H (mapCoeffAlgHom (r ≫ κ).hom) g = γ * ArcGroup.toLoopGroup k H K e) :
    ∃ t : E.toBun ⟶ M.toBun, t.map = κ ∧
      ∀ (ξ : Covector (X := bunStack X (hopfGroup k H)) M.toBun)
        (D : DerivedGeometry.tangentVectors ((bunStack X (hopfGroup k H)).p.map t).hom)
        (v : PointDerivation k H) (i : ℕ), (∀ b, D.1 (r.hom b) = 0) →
          (∀ p a, ∀ n < m, D.1 (s.hom (jetCoordinate p n a)) = if i ≤ n then
            z.hom (jetCoordinate p (n - i) (PointDerivation.leftInvariant v a)) else 0) →
          ξ.toFun t D = M.loopForm ξ (tangentAdjoint γ⁻¹ (loopVector K v i)) := by
  subst hf hl hz
  have hy : pointsMap k H (mapCoeffAlgHom κ.hom)
      (jetLoop s * pointsMap k H (mapCoeffAlgHom r.hom) g) =
        jetLoop (s ≫ κ) * γ * ArcGroup.toLoopGroup k H K e := by
    rw [map_mul, map_jetLoop, mul_assoc, ← he]
    rfl
  let N : OffPoint (hopfGroup k H) (pointCover ht) := P.push (ofBase H P.algebra m ≫ s ≫ κ)
  have h := Glueing.exists_hom_of_comp (N := N) (P.toPush (ofBase H P.algebra m ≫ s))
    (P.toPush (ofBase H P.algebra m ≫ s ≫ κ)) (κ := κ) rfl (y := jetLoop (s ≫ κ) * γ) (e := e)
      hy E M
  obtain ⟨t, ht', h⟩ := h
  refine ⟨t, ht', fun ξ D v i hr hs => ?_⟩
  have hD := exists_expansion D ht'
  obtain ⟨δ, hδ, hδ'⟩ := hD
  have hr' : r ≫ δ = (r ≫ κ) ≫ toDualNumbers (.of k K) :=
    CommAlgCat.hom_ext (AlgHom.ext fun b => TrivSqZeroExt.ext
      (congrArg (fun u : C ⟶ .of k K => u.hom (r.hom b)) hδ) ((hδ' _).trans (hr b)))
  have hs' := fun p a n hn => (hδ' (s.hom (jetCoordinate p n a))).trans (hs p a n hn)
  have hb := exists_map_jetLoop_mul hg hm r s hδ hr' hs'
  rw [he, ← mul_assoc] at hb
  obtain ⟨b, hb⟩ := hb
  refine (h ξ D δ (ofBase_comp_of_jetField s hδ hs' hm0).symm hδ hδ' _ b hb).trans
    (congrArg (M.loopForm ξ) ?_)
  rw [← LinearMap.comp_apply, ← tangentAdjoint_mul, mul_inv_rev, mul_inv_cancel_left]

end SatakeTheory.MainEquivalence

end
