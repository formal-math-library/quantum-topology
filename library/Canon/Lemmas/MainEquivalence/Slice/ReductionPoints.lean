import Canon.Lemmas.AffineGroup.Torsor.HomDerivation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Indecomposable
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Polar
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.MainEquivalence.OpenCell.Factorisation
import Canon.Lemmas.MainEquivalence.Separated.LoopCells
import Canon.Lemmas.Unicity.Density
import Canon.MainEquivalence.SliceDatum

/-!
# Rational points of horizontal reductions

Let `T` be a torsor with connection under a connected affine algebraic group and let `Q` be a
horizontal reduction of `T` to a subgroup of the parabolic subgroup `P` of a cocharacter. Over a
field `L` over which `T` has a rational point, another rational point lies in the reduction to `P`:
the open cell gives it as a fraction of functions on `Q`. At this point the connection lies in `P`.

## Main results

* `MainEquivalence.exists_gauge_attractor`: the rational point.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
  TrivSqZeroExt WithConv

namespace HopfAlgebra.WeightRep

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep φ n) {l : X →+ ℤ}
  {R : Type u} [CommRing R] [Algebra k R]

/-- If the product of the minors is a unit, all of them are. -/
theorem isUnit_lowMinor_of_lowProduct {g : Points k H R} (hg : IsUnit (pointHom g (V.lowProduct l)))
    (e : ℤ) : IsUnit (V.lowMinor l e g) := by
  by_cases h : ∃ i, e ≤ l (V.χ i)
  · obtain ⟨i, hi, hmin⟩ := Set.exists_min_image {i | e ≤ l (V.χ i)} (fun i => l (V.χ i))
      (Set.toFinite _) h
    have h1 : V.lowMinor l e g = V.lowMinor l (l (V.χ i)) g := by
      have h2 (j) : l (V.χ j) < e ↔ l (V.χ j) < l (V.χ i) :=
        ⟨fun h => h.trans_le hi, fun h => lt_of_not_ge fun h' => h.not_ge (hmin j h')⟩
      exact Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight h2)
        ((V.mat g).toSquareBlockProp fun j => l (V.χ j) < l (V.χ i))
    rw [h1]
    exact IsUnit.prod_univ_iff.1 (V.pointHom_lowProduct l g ▸ hg) i
  · have h1 : V.lowMinor l e g = (V.mat g).det := Matrix.det_submatrix_equiv_self
      (Equiv.subtypeUnivEquiv fun i => not_le.1 fun h' => h ⟨i, h'⟩) (V.mat g)
    rw [h1, ← Matrix.isUnit_iff_isUnit_det]
    exact .of_mul_eq_one (V.mat g⁻¹) (by rw [← V.mat_mul, mul_inv_cancel, V.mat_one])

end HopfAlgebra.WeightRep

namespace MainEquivalence

section Field

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]

/-- An element of an algebra over a field that divides its second image in the tensor square is a
unit. -/
theorem isUnit_of_one_tmul_eq_mul {a : A} (ha : a ≠ 0) {w : A ⊗[L] A}
    (h : (1 : A) ⊗ₜ[L] a = w * a ⊗ₜ 1) : IsUnit a := by
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff L a).1 ha)
  let m : A ⊗[L] A →ₗ[A] A := TensorProduct.AlgebraTensorModule.rid L A A ∘ₗ
    TensorProduct.AlgebraTensorModule.lTensor A A φ
  have h1 : m (w * a ⊗ₜ 1) = a * m w := by
    rw [← smul_eq_mul a, ← map_smul, Algebra.smul_def, mul_comm]
    rfl
  have h2 : algebraMap L A (φ a) = a * m w := by
    rw [← h1, ← h, Algebra.algebraMap_eq_smul_one]
    rfl
  exact isUnit_of_mul_isUnit_left (h2 ▸ (IsUnit.mk0 _ hφ).map _)

/-- An element of an algebra over a field with equal images in the tensor square is a scalar. -/
theorem exists_algebraMap_eq_of_tmul_one_eq [Nontrivial A] {a : A}
    (h : a ⊗ₜ[L] (1 : A) = 1 ⊗ₜ a) : ∃ c, algebraMap L A c = a := by
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff L (1 : A)).1 one_ne_zero)
  have h1 : φ 1 • a = φ a • (1 : A) := congrArg (fun z => TensorProduct.rid L A (φ.lTensor A z)) h
  exact ⟨(φ 1)⁻¹ * φ a, by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul, ← h1, inv_smul_smul₀ hφ]⟩

end Field

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Constant points are natural. -/
theorem constantPoint_natural {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (ψ : R →ₐ[k] S) (g : H →ₐ[k] k) :
    pointsMap k H ψ (constantPoint R g) = constantPoint S g :=
  Units.ext (WithConv.ext (AlgHom.ext fun _ => ψ.commutes _))

/-- Conjugation of functions by a rational point, at a point. -/
theorem pointHom_pointConjugation {R : Type u} [CommRing R] [Algebra k R] (c : Points k H R)
    (g : H →ₐ[k] k) (f : H) : pointHom c (pointConjugation g f) =
      pointHom (constantPoint R g * c * (constantPoint R g)⁻¹) f := by
  rw [pointConjugation_eq]
  have h1 := constantPoint_natural (pointHom c) g
  have h2 : pointsMap k H (pointHom c) (universalPoint k H) = c :=
    Units.ext (WithConv.ext (AlgHom.comp_id _))
  have h3 : pointsMap k H (pointHom c) (constantPoint H g * universalPoint k H *
      (constantPoint H g)⁻¹) = constantPoint R g * c * (constantPoint R g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, h1, h2]
  exact congrArg (pointHom · f) h3

variable [IsAlgClosed k] [Algebra.FiniteType k H]

/-- Some translate by a rational point of a function that does not vanish at the unit does not
vanish at a given point. -/
theorem exists_pointHom_mul_constantPoint_ne_zero {R : Type u} [CommRing R] [Algebra k R]
    [Nontrivial R] (m : Points k H R) {f : H} (hf : Coalgebra.counit (R := k) f ≠ 0) :
    ∃ g : H →ₐ[k] k, pointHom (m * constantPoint R g) f ≠ 0 := by
  by_contra! h
  obtain ⟨𝔪, h𝔪, hm⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (pointHom m : H →ₐ[k] R))
  obtain ⟨g, rfl⟩ := Unicity.exists_algHom_ker_eq (k := k) 𝔪
  have h1 {S : Type u} [CommRing S] [Algebra k S] (p : Points k H S) :
      pointHom p (rightShift (pointInv g) f) = pointHom (p * constantPoint S (pointInv g)) f := by
    rw [pointHom_mul]
    simp only [rightShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    induction Coalgebra.comul (R := k) f with
    | zero => simp
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul x y =>
      have h2 : pointHom (constantPoint S (pointInv g)) y = algebraMap k S (pointInv g y) := rfl
      simp [h2, Algebra.smul_def, mul_comm]
  have h2 : g (rightShift (pointInv g) f) = 0 := hm ((h1 m).trans (h _))
  rw [apply_rightShift] at h2
  refine hf (Eq.trans ?_ h2)
  exact congrArg (fun p : WithConv (H →ₐ[k] k) => p.ofConv f) (mul_inv_cancel (toConv g)).symm

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **A horizontal reduction to a subgroup of a parabolic subgroup has a rational point** over every
field over which the torsor has one. -/
theorem exists_gauge_attractor {S L H' : Type u} [CommRing S] [Algebra k S]
    [Field L] [Algebra k L] [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} {g₀ : H →ₐ[k] k}
    (hπ : ∀ f ∈ attractorIdeal (innerAction P.torus) l, π (pointConjugation g₀ f) = 0)
    {T : AffineTorsor k H S} {Q : AffineTorsor k H' S} (r : HomAlong π (AlgHom.id k S) T Q)
    {d : Derivation k S S} {δ : Derivation k T.A T.A} (hδ : T.IsConnectionOver d δ)
    {δ' : Derivation k Q.A Q.A} (hδ' : Q.IsConnectionOver d δ')
    (hr : ∀ a, r.toAlgHom (δ a) = δ' (r.toAlgHom a)) {D : Derivation k L L} {x : T.A →ₐ[k] L}
    {c : Points k H (DualNumber L)} (hc : IsConnectionAt T.isAlgebraCoaction δ D x c) :
    ∃ g : Points k H L, ∀ f ∈ attractorIdeal (innerAction P.torus) l,
      pointHom (gauge D c g) f = 0 := by
  -- the reduction over the field
  let χ : S →ₐ[k] L := x.comp (IsScalarTower.toAlgHom k S T.A)
  have hχ (s : S) : D (χ s) = 1 * χ (d s) := by
    have h1 := congrArg (fun φ => snd (φ (algebraMap S T.A s))) hc
    simp only [T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver] at h1
    simpa [hδ.apply_algebraMap, χ] using h1
  obtain ⟨U, q⟩ : Σ' U : AffineTorsor k H' L, AffineTorsor.Hom χ Q U := ⟨_, Q.baseChangeHom χ⟩
  obtain ⟨δ'', -, hδL, hδQ⟩ := q.exists_derivation δ' hδ'.isEquivariant hδ'.apply_algebraMap D hχ
  have := U.isTorsor.faithfullyFlat
  have : Nontrivial U.A := (TensorProduct.rid L U.A).symm.toEquiv.nontrivial
  let r' : HomAlong π χ T U := r.homComp q fun _ => rfl
  let ι : L →ₐ[k] U.A := IsScalarTower.toAlgHom k L U.A
  -- the two points of the torsor differ by a point of the group
  obtain ⟨a, ha, -⟩ := T.existsUnique_act_eq (ι.comp x) r'.toAlgHom fun s =>
    (r'.map_algebraMap s).symm
  -- its images in the tensor square
  let j₁ : U.A →ₐ[k] U.A ⊗[L] U.A := Algebra.TensorProduct.includeLeft
  let j₂ : U.A →ₐ[k] U.A ⊗[L] U.A :=
    (Algebra.TensorProduct.includeRight : U.A →ₐ[L] U.A ⊗[L] U.A).restrictScalars k
  have hj (b : L) : j₁ (ι b) = j₂ (ι b) :=
    (Algebra.TensorProduct.algebraMap_apply ..).symm.trans
      ((Algebra.TensorProduct.includeRight : U.A →ₐ[L] U.A ⊗[L] U.A).commutes b).symm
  obtain ⟨t, ht, -⟩ := U.existsUnique_act_eq j₁ j₂ hj
  have hx : j₁.comp (ι.comp x) = j₂.comp (ι.comp x) := AlgHom.ext fun y => hj (x y)
  have h1 : pointsMap k H j₂ a = pointsMap k H j₁ a * Points.comap π t := by
    refine (T.existsUnique_act_eq (j₂.comp (ι.comp x)) (j₂.comp r'.toAlgHom) fun s => ?_).unique
      ?_ ?_
    · exact congrArg j₂ (r'.map_algebraMap s).symm
    · rw [← T.comp_act, ha]
    · rw [T.act_mul, ← hx, ← T.comp_act, ha, ← r'.act_comp, ht]
  -- the inverse, moved by rational points into the open cell
  let c₀ (R : Type u) [CommRing R] [Algebra k R] : Points k H R := constantPoint R g₀
  let p := c₀ (U.A ⊗[L] U.A) * Points.comap π t * (c₀ (U.A ⊗[L] U.A))⁻¹
  have hp : p ∈ attractorPoints P.torus l (U.A ⊗[L] U.A) := mem_attractorPoints.2 fun f hf => by
    rw [← pointHom_pointConjugation]
    exact (congrArg (pointHom t) (hπ f hf)).trans (map_zero _)
  obtain ⟨n, -, V, -⟩ := exists_weightRep P.torus
  obtain ⟨γ, hγ⟩ := exists_pointHom_mul_constantPoint_ne_zero (c₀ U.A * a⁻¹) (f := V.lowProduct l)
    (by
      have h2 : pointHom (1 : Points k H k) (V.lowProduct l) = 1 := by
        rw [V.pointHom_lowProduct]
        exact Finset.prod_eq_one fun i _ => V.lowMinor_one _
      rw [pointHom_one] at h2
      exact h2 ▸ one_ne_zero)
  set m := c₀ U.A * a⁻¹ * constantPoint U.A γ
  have hm : pointsMap k H j₂ m = p⁻¹ * pointsMap k H j₁ m := by
    simp only [m, p, c₀, map_mul, map_inv, h1, constantPoint_natural]
    group
  have hm' : IsUnit (pointHom m (V.lowProduct l)) := by
    refine isUnit_of_one_tmul_eq_mul hγ (w := pointHom p⁻¹ (V.lowProduct l)) ?_
    refine (congrArg (pointHom · (V.lowProduct l)) hm).trans ?_
    change _ = _ * pointHom (pointsMap k H j₁ m) (V.lowProduct l)
    simp only [V.pointHom_lowProduct, V.lowMinor_mul_left (mem_attractorPoints.1 (inv_mem hp)),
      Finset.prod_mul_distrib]
  obtain ⟨b, u, hb, hu, hbu⟩ := V.exists_attractor_mul_unipotent l m
    (V.isUnit_lowMinor_of_lowProduct hm')
  -- the unipotent factor has values in the field
  have hu' : pointsMap k H j₁ u = pointsMap k H j₂ u := by
    let I := unipotentIdeal (innerAction P.torus) (-l)
    have h2 (j : U.A →ₐ[k] U.A ⊗[L] U.A) : pointsMap k H j u ∈ (subgroupPoints I).range :=
      exists_subgroupPoints_eq _ fun f hf => (congrArg j (hu f hf)).trans (map_zero j)
    have h3 (j : U.A →ₐ[k] U.A ⊗[L] U.A) :
        pointsMap k H j b ∈ attractorPoints P.torus l (U.A ⊗[L] U.A) :=
      pointsMap_mem_attractorPoints j (mem_attractorPoints.2 hb)
    have h4 : pointsMap k H j₁ u * (pointsMap k H j₂ u)⁻¹ =
        (pointsMap k H j₁ b)⁻¹ * p * pointsMap k H j₂ b := by
      rw [← hbu, map_mul, map_mul] at hm
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, hm]
      group
    refine mul_inv_eq_one.1 (eq_one_of_attractor_of_unipotent (innerAction P.torus) l
      (mem_attractorPoints.1 ?_) ?_)
    · rw [h4]
      exact mul_mem (mul_mem (inv_mem (h3 j₁)) hp) (h3 j₂)
    · obtain ⟨w, hw⟩ := mul_mem (h2 j₁) (inv_mem (h2 j₂))
      exact hw ▸ fun f hf => subgroupPoints_vanish I w hf
  obtain ⟨v, rfl⟩ := CellDatum.exists_pointsMap_eq (φ := ι) (algebraMap L U.A).injective u
    fun f => exists_algebraMap_eq_of_tmul_one_eq (congrArg (pointHom · f) hu')
  -- the connection at the reduction is trivial
  have hy (t : T.A) : δ'' (r'.toAlgHom t) = r'.toAlgHom (δ t) := by
    refine (hδQ (r.toAlgHom t)).trans ?_
    rw [map_one, one_mul, ← hr]
    rfl
  have h2 : IsConnectionAt T.isAlgebraCoaction δ δ'' (T.act (ι.comp x) a) _ :=
    (hc.comp_left ι hδL).act hδ.isEquivariant a
  rw [ha] at h2
  have h3 : IsConnectionAt T.isAlgebraCoaction δ δ'' r'.toAlgHom 1 := by
    refine (T.act_one _).trans (AlgHom.ext fun t => TrivSqZeroExt.ext ?_ ?_)
    · simp
    · simpa using hy t
  have h4 := (existsUnique_isConnectionAt T.isTorsor fun s => hy (algebraMap S T.A s)).unique h2 h3
  refine ⟨constantPoint L γ * v⁻¹, mem_attractorPoints.1 (mem_attractorPoints_of_pointsMap
    (ψ := DualNumber.mapAlgHom ι 1) (fun y z h => ?_) ?_)⟩
  · exact TrivSqZeroExt.ext ((algebraMap L U.A).injective (by simpa [ι] using congrArg fst h))
      ((algebraMap L U.A).injective (by simpa [ι] using congrArg snd h))
  · have h5 : a = pointsMap k H ι (constantPoint L γ * v⁻¹) * b⁻¹ * c₀ U.A := by
      rw [map_mul, map_inv, constantPoint_natural, mul_assoc (constantPoint U.A γ), ← mul_inv_rev,
        hbu]
      simp only [m]
      group
    have h6 : (DualNumber.mapAlgHom ι 1).comp (flow D) = (flow δ'').comp ι :=
      AlgHom.ext fun z => by ext <;> simp [ι, hδL]
    have h7 : (DualNumber.mapAlgHom ι 1).comp (inlAlgHom k L L) = (inlAlgHom k U.A U.A).comp ι :=
      AlgHom.ext fun z => by ext <;> simp
    rw [mul_assoc, inv_mul_eq_one] at h4
    replace h4 := eq_mul_inv_of_mul_eq h4.symm
    have h8 : pointsMap k H (DualNumber.mapAlgHom ι 1) (gauge D c (constantPoint L γ * v⁻¹)) =
        (pointsMap k H (flow δ'') b)⁻¹ * pointsMap k H (inlAlgHom k U.A U.A) b := by
      rw [gauge, map_mul, map_mul, map_inv, pointsMap_pointsMap_apply, pointsMap_pointsMap_apply,
        h6, h7, ← pointsMap_pointsMap_apply, ← pointsMap_pointsMap_apply, h4, h5]
      generalize pointsMap k H ι (constantPoint L γ * v⁻¹) = g
      simp only [map_mul, map_inv, c₀, constantPoint_natural]
      group
    rw [h8]
    exact mul_mem (inv_mem (pointsMap_mem_attractorPoints _ (mem_attractorPoints.2 hb)))
      (pointsMap_mem_attractorPoints _ (mem_attractorPoints.2 hb))

end MainEquivalence
