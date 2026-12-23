import Canon.Lemmas.MainEquivalence.DeepBundles.LeviCentre
import Canon.Lemmas.MainEquivalence.Parabolic.LeviNormal
import Canon.Lemmas.MainEquivalence.Separated.LoopCells
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning
import Canon.MainEquivalence.SliceDatum
import Canon.MainEquivalence.WeightMatrices

/-!
# Twists of a connection by a central cocharacter

Let `M` be the centraliser of a cocharacter `l` of a torus. The point `l (1 + ε f)` is central in
`M`. Its product with the element `c` of a connection under `M` is the element of another
connection. The two connections have reductions to the same parabolic subgroups of `M`.

## Main results

* `MainEquivalence.IsConnectionAt.comp_along`: the element of an induced connection.
* `HopfAlgebra.WeightRep.map_snd_mem_lieMatrices`: its matrix is one of the Lie algebra.
* `MainEquivalence.commute_twistPoint`: the point `l (1 + ε f)` is central.
* `MainEquivalence.attractorIdeal_le_fixedIdeal_of_gauge`: the parabolic subgroups.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral Module PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open TrivSqZeroExt

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Points over dual numbers that lie over `1` are multiplied by adding their tangent vectors. -/
theorem HopfAlgebra.eq_mul_of_snd {F : Type u} [CommRing F] [Algebra k F]
    {c g h : Points k H (DualNumber F)} (hc : pointsMap k H (fstHom k F F) c = 1)
    (hg : pointsMap k H (fstHom k F F) g = 1) (hh : pointsMap k H (fstHom k F F) h = 1)
    (hs : ∀ a, (pointHom c a).snd = (pointHom g a).snd + (pointHom h a).snd) : c = g * h := by
  obtain ⟨D, rfl⟩ := exists_tangentPoint_eq hg
  obtain ⟨D', rfl⟩ := exists_tangentPoint_eq hh
  obtain ⟨D'', rfl⟩ := exists_tangentPoint_eq hc
  have h (E : tangentSpace k H F) (a) : (pointHom (tangentPoint E) a).snd = (E : H →ₗ[k] F) a :=
    snd_tangentAlgHom E a
  rw [← tangentPoint_add]
  exact congrArg _ (Subtype.ext (LinearMap.ext fun a ↦ by
    rw [← h, hs, h, h]
    rfl))

/-- The matrix of a point over dual numbers that lies over `1` is one of the Lie algebra. -/
theorem HopfAlgebra.WeightRep.map_snd_mem_lieMatrices [Algebra.FiniteType k H] {F Λ : Type u}
    [Field F] [Algebra k F] [AddCommGroup Λ] {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {n : ℕ}
    (V : WeightRep φ n) {c : Points k H (DualNumber F)}
    (hc : pointsMap k H (fstHom k F F) c = 1) : (V.mat c).map snd ∈ V.lieMatrices F := by
  obtain ⟨D, rfl⟩ := exists_tangentPoint_eq hc
  let b : Basis _ k (PointDerivation k H) := Module.finBasis k (adjointComodule k H)
  obtain ⟨v, hv, -⟩ := RightComodule.exists_formOfRow_eq b (δ := (D : H →ₗ[k] F)) fun x y ↦ by
    rw [D.2, Algebra.smul_def, Algebra.smul_def, mul_comm (D.1 x)]
  have h : (V.mat (tangentPoint D)).map snd = ∑ j, v j • Matrix.of fun i i' ↦
      algebraMap k F (PointDerivation.toForm k H (b j) (V.c i i')) := by
    ext i i'
    refine (snd_tangentAlgHom D (V.c i i')).trans ?_
    rw [← hv, RightComodule.formOfRow_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Algebra.smul_def, mul_comm]
  exact h ▸ sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b j, rfl⟩)

namespace MainEquivalence

section Connection

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {T : AffineTorsor k H A} {D : Derivation k B B} {ε : Derivation k T T}

/-- The element of an induced connection. -/
theorem IsConnectionAt.comp_along {L : Type u} [CommRing L] [HopfAlgebra k L] {π : H →ₐc[k] L}
    {U : AffineTorsor k L A} (r : HomAlong π (AlgHom.id k A) T U) {δ : Derivation k U U}
    (hr : ∀ a, r.toAlgHom (ε a) = δ (r.toAlgHom a)) {y : U →ₐ[k] B}
    {c : Points k L (DualNumber B)} (hc : IsConnectionAt U.isAlgebraCoaction δ D y c) :
    IsConnectionAt T.isAlgebraCoaction ε D (y.comp r.toAlgHom) (Points.comap π c) := by
  have h : (U.act ((flow D).comp y) c).comp r.toAlgHom =
      T.act (((flow D).comp y).comp r.toAlgHom) (Points.comap π c) := r.act_comp _ c
  have h' : U.act ((flow D).comp y) c = displace δ y := hc
  rw [h'] at h
  refine h.symm.trans (AlgHom.ext fun a ↦ ?_)
  ext <;> simp [hr]

end Connection

variable {F Λ : Type u} [CommRing F] [Algebra k F] [AddCommGroup Λ]
  (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ)

/-- The point `l (1 + ε f)` of a torus. -/
def twistPoint (f : F) : Points k H (DualNumber F) :=
  torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) (dualCharacter ((zmultiplesHom F f).comp l))

/-- The point `l (1 + ε f)` lies over `1`. -/
theorem pointsMap_fst_twistPoint (f : F) :
    pointsMap k H (fstHom k F F) (twistPoint φ l f) = 1 := by
  rw [twistPoint, pointsMap_torusPoint, ← torusPoint_one φ]
  exact congrArg _ (MonoidHom.ext fun x ↦ fst_dualCharacter _ x)

/-- The tangent vector of the point `l (1 + ε f)`. -/
theorem snd_twistPoint (f : F) (a : H) : (pointHom (twistPoint φ l f) a).snd =
    f * algebraMap k F (PointDerivation.toForm k H (torusLie φ ((Int.castAddHom k).comp l)) a) := by
  rw [toForm_torusLie]
  change (AddMonoidAlgebra.lift k (DualNumber F) Λ _ (φ a)).snd = _
  generalize φ a = q
  induction q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, snd_add, hp, hq, mul_add]
  | single x r =>
    rw [AddMonoidAlgebra.lift_single, characterForm_single, snd_smul, snd_dualCharacter]
    simp [Algebra.smul_def, mul_left_comm, mul_comm]

/-- The matrix of the point `l (1 + ε f)`. -/
theorem map_snd_mat_twistPoint {n : ℕ} (V : WeightRep φ n) (f : F) :
    (V.mat (twistPoint φ l f)).map snd = f • Matrix.diagonal fun i ↦ ((l (V.χ i) : ℤ) : F) := by
  rw [twistPoint, V.mat_torusPoint]
  ext i j
  by_cases h : i = j
  · subst h
    simp [mul_comm]
  · simp [h]

/-- **The point `l (1 + ε f)` is central** in the centraliser of `l`. -/
theorem commute_twistPoint (f : F)
    (g : Points k (H ⧸ fixedIdeal (innerAction φ) l) (DualNumber F)) :
    Commute g (twistPoint (leviTorus φ l) l f) := by
  let ψ : LaurentPolynomial k →ₐ[k] DualNumber F :=
    AddMonoidAlgebra.lift k (DualNumber F) ℤ (dualCharacter (zmultiplesHom F f))
  have e : dualCharacter ((zmultiplesHom F f).comp l) =
      (ψ : LaurentPolynomial k →* DualNumber F).comp (SatakeTheory.Parabolic.cocharacterPoint l k) :=
    MonoidHom.ext fun x ↦ ((AddMonoidAlgebra.lift_single _ (l x.toAdd) (1 : k)).trans
      (one_smul k _)).symm
  have h := isCentralPoint_torusPoint φ l k _ ψ g
  rwa [pointsMap_torusPoint, ← e] at h

/-- Gauge transformations of a subgroup are some of the group. -/
theorem gauge_comap [IsAlgClosed k] {I : Ideal H} [I.IsHopfIdeal k] (d : Derivation k F F)
    (c : Points k (H ⧸ I) (DualNumber F)) (g : Points k (H ⧸ I) F) :
    gauge d (Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) I) c) (subgroupPoints I g) =
      Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) I) (gauge d c g) := by
  rw [gauge, gauge, map_mul, map_mul, map_inv]
  rfl

/-- **A twist keeps the reductions** of a connection under the centraliser `M` of `l` to parabolic
subgroups: if no such reduction of the connection is proper, the attractor of `x` contains `M` as
soon as the twisted connection has a reduction to it. -/
theorem attractorIdeal_le_fixedIdeal_of_gauge [IsAlgClosed k] {φ : H →ₐc[k] AddMonoidAlgebra k Λ}
    {l x : Λ →+ ℤ} {d : Derivation k F F} {f : F}
    {c : Points k (H ⧸ fixedIdeal (innerAction φ) l) (DualNumber F)}
    (hc : ∀ g, (∀ a ∈ attractorIdeal (innerAction (leviTorus φ l)) x,
      pointHom (gauge d c g) a = 0) → attractorIdeal (innerAction (leviTorus φ l)) x = ⊥)
    {m : Points k H F} (hm : ∀ a ∈ fixedIdeal (innerAction φ) l, pointHom m a = 0)
    (h : ∀ a ∈ attractorIdeal (innerAction φ) x, pointHom (gauge d (Points.comap
      (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) l))
        (c * twistPoint (leviTorus φ l) l f)) m) a = 0) :
    attractorIdeal (innerAction φ) x ≤ fixedIdeal (innerAction φ) l := by
  obtain ⟨m, rfl⟩ := exists_subgroupPoints_eq _ hm
  let t := twistPoint (leviTorus φ l) l f
  have ht : gauge d (c * t) m = gauge d c m * t := by
    simp only [gauge, mul_assoc]
    rw [(commute_twistPoint φ l f _).eq]
  have h₁ : gauge d c m * t ∈ attractorPoints (leviTorus φ l) x (DualNumber F) := by
    rw [mem_attractorPoints, ← map_attractorIdeal]
    refine fun a ha ↦ (Ideal.map_le_iff_le_comap (K := RingHom.ker (pointHom _))).2
      (fun b hb ↦ ?_) ha
    have := h b hb
    rw [gauge_comap, ht] at this
    exact this
  have h₂ := hc m (mem_attractorPoints.1 ((Subgroup.mul_mem_cancel_right _
    (torusPoint_mem_attractorPoints (leviTorus φ l) x _)).1 h₁))
  rw [← map_attractorIdeal, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h₂
  exact h₂

end MainEquivalence

end
