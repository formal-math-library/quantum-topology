/-
Lattices with connections over a family of flags.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseFlow
import Canon.Lemmas.StatementNotions.GenusOne.BaseLeading
import Canon.Lemmas.StatementNotions.GenusOne.BasePoint
import Canon.Lemmas.StatementNotions.GenusOne.BasePointFree
import Canon.Lemmas.StatementNotions.GenusOne.DeterminantForms
import Canon.Lemmas.StatementNotions.GenusOne.EigenvectorField
import Canon.Lemmas.StatementNotions.GenusOne.FibreDimension
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint
import Canon.Lemmas.StatementNotions.GenusOne.FreePoint
import Canon.Lemmas.StatementNotions.GenusOne.LatticeConnection
import Canon.Lemmas.StatementNotions.GenusOne.RootVector

/-!
# Lattices with connections over a family of flags

Lemmas only.  The flags that contain a given element of a reductive group form a projective scheme
over the group, with homogeneous coordinates in an irreducible representation.  The tangent vectors
of the group act on its functions, by conjugation.  A lattice on which the torus and the root
vectors act by the Leibniz rule is a vector bundle near the fibre over a semisimple element `s`, if
it is free at the highest line: the points where its determinants vanish are stable under the
centraliser of `s`, which moves each flag of the fibre to one that has the highest line as a limit.

## Main results

* `StatementNotions.GenusOne.exists_etaleExtension_coordinates`: the coordinates of the general flag
  move by the representation.
* `StatementNotions.GenusOne.exists_algHom_chartRing`: the highest line is a point of the family.
* `StatementNotions.GenusOne.projective_span_of_connection`
-/

open HopfAlgebra IsLocalRing Module
open Multiplicative (ofAdd)

universe u

namespace StatementNotions.GenusOne

/-- The base locus is a cone. -/
theorem smul_mem_baseLocus {R K k ι : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    [Field k] [Algebra k K] {x : ι → K} {D : Submodule R K} {v : ι → k}
    (hv : v ∈ baseLocus R k x D) (a : k) : a • v ∈ baseLocus R k x D := by
  intro n f hf hfx
  have h : MvPolynomial.eval (a • v) f = a ^ n * MvPolynomial.eval v f := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 : ∏ i ∈ d.support, a ^ d i = a ^ n := by
      rw [Finset.prod_pow_eq_pow_sum, ← hf (MvPolynomial.mem_support_iff.1 hd),
        Finsupp.weight_apply]
      simp [Finsupp.sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, h1]
    ring
  rw [h, hv n f hf hfx, mul_zero]

/-- The conjugation by a tangent vector of the torus fixes the points of the torus. -/
theorem apply_conjugationField_torusLie {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ k) (s : Multiplicative X →* k)
    (f : H) : (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) s).toAlgHom
      (PointDerivation.conjugationField (torusLie φ l) f) = 0 := by
  let A := AddMonoidAlgebra k X
  let φ' : H →ₗ[k] A := (φ : H →ₐ[k] A).toLinearMap
  let σ : A →ₗ[k] k := (AddMonoidAlgebra.lift k k X s).toLinearMap
  have h (F G : A →ₗ[k] k) : (WithConv.toConv (F ∘ₗ φ') * WithConv.toConv (G ∘ₗ φ')).ofConv f =
      LinearMap.mul' k k (TensorProduct.map F G (Coalgebra.comul (φ f))) := by
    rw [LinearMap.convMul_apply, ← show TensorProduct.map φ' φ' (Coalgebra.comul (R := k) f) =
      Coalgebra.comul (φ f) from CoalgHomClass.map_comp_comul_apply φ f,
      ← LinearMap.comp_apply (TensorProduct.map F G), ← TensorProduct.map_comp]
  refine (PointDerivation.apply_conjugationField (σ ∘ₗ φ') _ _).trans ?_
  rw [WithConv.ofConv_sub, LinearMap.sub_apply, sub_eq_zero]
  refine (h (characterForm l) σ).trans (Eq.trans ?_ (h σ (characterForm l)).symm)
  conv_lhs => rw [← Coalgebra.comm_comul k (φ f)]
  induction Coalgebra.comul (R := k) (φ f) using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul y z => simp [mul_comm]

/-- The weights of a faithful representation separate the points of the torus. -/
theorem eq_of_forall_weight {k H X R : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} (hT : Function.Surjective T) {n : ℕ}
    {V : WeightRep T n} (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    [CommRing R] [Algebra k R] {t t' : Multiplicative X →* R}
    (h : ∀ l, t (ofAdd (V.χ l)) = t' (ofAdd (V.χ l))) : t = t' := by
  have h1 : (AddMonoidAlgebra.lift k R X t).comp (T : H →ₐ[k] AddMonoidAlgebra k X) =
      (AddMonoidAlgebra.lift k R X t').comp (T : H →ₐ[k] AddMonoidAlgebra k X) := by
    refine AlgHom.ext_of_adjoin_eq_top hV ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change AddMonoidAlgebra.lift k R X t (T (V.c i j)) =
      AddMonoidAlgebra.lift k R X t' (T (V.c i j))
    rw [V.torus_c]
    split_ifs
    · rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, h]
    · rw [map_zero, map_zero]
  refine MonoidHom.ext fun x => ?_
  obtain ⟨f, hf⟩ := hT (AddMonoidAlgebra.single x.toAdd 1)
  have h2 := AlgHom.congr_fun h1 f
  change AddMonoidAlgebra.lift k R X t (T f) = AddMonoidAlgebra.lift k R X t' (T f) at h2
  rwa [hf, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, one_smul, one_smul] at h2

variable {k H L R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}
  (hb : ∀ i ∈ D.lpos, b.IsPos i) {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)

include hb hr

/-- The general point of the Borel subgroup keeps the flag of each representation. -/
theorem isFlagged_borelPt [CommRing L] [Algebra k L] {n : ℕ} (V : WeightRep D.torus n)
    (t : Multiplicative X →* L) (a : ι → L) : V.IsFlagged r (D.borelPt t a) t := by
  have h (l : List ι) (hl : ∀ i ∈ l, b.IsPos i) :
      V.IsFlagged r (l.map fun i => D.x i (a i)).prod 1 := by
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, ← show D.tor (1 : Multiplicative X →* L) = 1 from
        torusPoint_one D.torus]
      exact WeightRep.isFlagged_tor 1
    | cons i l ih =>
      have h1 := (WeightRep.isFlagged_x (V := V) hr (hl i (by simp)) (a i)).mul
        (ih fun j hj => hl j (by simp [hj]))
      rwa [one_mul] at h1
  have h1 := (WeightRep.isFlagged_tor (V := V) (r := r) t).mul (h _ hb)
  rwa [mul_one] at h1

variable [Algebra.FiniteType k H] (hD : Function.Surjective D.torus) {d : ℕ} {c : Fin d → Fin d → H}
  (hc : FDComod.IsComatrix (k := k) c) {χ : Fin d → X}
  (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
  {i₀ : Fin d} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
  [Field L] [Algebra k L] [Algebra H L]

include hD hc hχ hi₀

/-- The coordinates of the general flag move by the representation. -/
theorem exists_etaleExtension_coordinates [IsScalarTower k H L] [Algebra.FormallyEtale H L]
    {t : Multiplicative X →* L} (ht : Function.Injective t) {a : ι → L}
    (ha : (D.flagPt t a).toAlgHom = IsScalarTower.toAlgHom k H L) {x : Fin d → L} {u : L}
    (hx : ∀ j, x j = u * (D.lowerPt a).toAlgHom (c j i₀)) (v : PointDerivation k H) :
    ∃ θ, ∀ j, v.conjugationField.etaleExtension L (x j) =
      ∑ l, PointDerivation.toForm k H v (c j l) • x l + θ * x j := by
  obtain ⟨n, V, -, hV, -⟩ := exists_weightRep_of_comatrix hc hχ
  exact exists_conjugationField_coordinates D b hr V (CellDatum.borelPt_mem_borel hb _ a) ha
    (fun t₁ h₁ => (eq_of_forall_weight hD hV fun l => (h₁.2 l).symm.trans
      ((isFlagged_borelPt hb hr V _ a).2 l)) ▸ ht) hc hχ hi₀ hx v

variable [Finite ι] [D.P.IsReduced] [IsAlgClosed k] (s : Multiplicative X →* k) [CommRing R]
  [Algebra k R] [Algebra H R] (p : R →ₐ[k] k)
  (hp : ∀ f, p (algebraMap H R f) = (D.tor s).toAlgHom f) [Algebra R L] [IsScalarTower k H L]
  [IsScalarTower k R L] [IsScalarTower H R L] {K : Type*} [CommRing K] [IsLocalRing K] [Algebra k K]
  [Algebra K L] [IsScalarTower k K L] {t : Multiplicative X →* K}
  (ht : ∀ z, t z - algebraMap k K (s z) ∈ maximalIdeal K) {a : ι → L}
  (ha : (D.flagPt ((algebraMap K L : K →* L).comp t) a).toAlgHom = IsScalarTower.toAlgHom k H L)
  {x : Fin d → L} {u : L} (hx : ∀ j, x j = u * (D.lowerPt a).toAlgHom (c j i₀))

include hp ht ha hx

/-- The points of the family of flags above the point `s` of the torus are flags that `s` keeps,
with the eigenvalues of `s`. -/
theorem exists_isFlagged_of_chartRing {i : Fin d} (hx0 : x i ≠ 0)
    (hK : ∀ f : K, algebraMap K L f ∈ chartRing R x i) (φ : chartRing R x i →ₐ[k] k)
    (hφ : ∀ f, φ (algebraMap R _ f) = p f) :
    ∃ (n : ℕ) (V : WeightRep D.torus n) (g : Points k H k) (e : k),
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤ ∧
      V.IsFlagged r (g⁻¹ * D.tor s * g) s ∧
      ∀ j (h : x j / x i ∈ chartRing R x i), g.toAlgHom (c j i₀) = e * φ ⟨_, h⟩ := by
  obtain ⟨n, V, σ, hV, hσ, hVc, hVχ, hJ⟩ := exists_weightRep_of_comatrix hc hχ
  let A := (chartRing R x i).restrictScalars k
  let τ : Multiplicative X →* L := (algebraMap K L : K →* L).comp t
  have hgσ (j : Fin d) : u * V.mat (D.lowerPt a) (σ j) (σ i₀) = x j := by
    rw [hx, V.mat_apply, hVc]
    rfl
  have hgi : V.mat (D.lowerPt a) (σ i) (σ i₀) ≠ 0 := fun h => hx0 (by rw [← hgσ, h, mul_zero])
  have hu : u ≠ 0 := fun h => hx0 (by rw [← hgσ, h, zero_mul])
  have hratio (j : Fin d) : V.mat (D.lowerPt a) (σ j) (σ i₀) / V.mat (D.lowerPt a) (σ i) (σ i₀) =
      x j / x i := by
    rw [← hgσ, ← hgσ, mul_div_mul_left _ _ hu]
  have hxA (j : Fin d) : x j / x i ∈ chartRing R x i := Algebra.subset_adjoin ⟨j, rfl⟩
  have hH (f : H) : (D.lowerPt a * D.borelPt τ a * (D.lowerPt a)⁻¹).toAlgHom f =
      algebraMap R L (algebraMap H R f) :=
    (AlgHom.congr_fun ha f).trans (IsScalarTower.algebraMap_apply H R L f)
  obtain ⟨x', g', t', h1, h2, -, h4, h5⟩ := exists_isFlagged_of_algHom hD V hV b hr (i₀ := σ i₀)
    (J := Set.range σ) hJ ⟨i₀, rfl⟩ (by
      rintro _ ⟨j, rfl⟩ hj
      rw [WeightRep.exps, WeightRep.exps, hVχ, hVχ]
      exact hi₀ j fun h => hj (h ▸ rfl))
    (y := D.borelPt τ a) (CellDatum.borelPt_mem_borel hb _ _) (g := D.lowerPt a) (A := A)
    (fun f => (hH f).symm ▸ (chartRing R x i).algebraMap_mem _) hgi (fun j => by
      by_cases hj : j ∈ Set.range σ
      · obtain ⟨j, rfl⟩ := hj
        rw [hratio]
        exact hxA j
      · rw [V.mat_apply, hJ j hj _ ⟨i₀, rfl⟩, map_zero, zero_div]
        exact zero_mem _) φ
  have hφ' (z : L) (hz : z ∈ chartRing R x i) (f : R) (h : z = algebraMap R L f) :
      φ ⟨z, hz⟩ = p f := by
    subst h
    exact hφ f
  obtain rfl : x' = D.tor s := Points.toAlgHom_injective <| AlgHom.ext fun f =>
    (h1 f).trans ((hφ' _ _ _ (hH f)).trans (hp f))
  have hs (z : Multiplicative X) : φ ⟨τ z, hK (t z)⟩ = s z := by
    let ψ : K →ₐ[k] k := φ.comp ((IsScalarTower.toAlgHom k K L).codRestrict A hK)
    have h := ht z
    rw [← eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ψ fun c =>
      ⟨algebraMap k K c, ψ.commutes c⟩), RingHom.mem_ker, map_sub, sub_eq_zero] at h
    exact h.trans (ψ.commutes _)
  exact ⟨n, V, g', V.mat g' (σ i) (σ i₀), hV, ⟨h2.1, fun l => (h2.2 l).trans
    ((h5 τ (isFlagged_borelPt hb hr V τ a) l (hK _)).trans (hs _))⟩, fun j h => hVc j i₀ ▸
    (h4 (σ j)).trans ((mul_comm _ _).trans (congrArg _ (congrArg φ (Subtype.ext (hratio j)))))⟩

variable [IsLocalRing R] [IsScalarTower k H R] [Algebra.FormallyEtale H R]
  [Algebra.FormallyEtale H L] (hs : ∀ w ∈ Subgroup.closure (Set.range D.P.reflection),
    (∀ x, s (ofAdd (w x)) = s (ofAdd x)) →
      w ∈ Subgroup.closure (D.P.reflection '' {i | s (ofAdd (D.P.root i)) = 1}))
  (ht' : Function.Injective ((algebraMap K L : K →* L).comp t)) (hx0 : ∀ j, x j ≠ 0)
  (hK : ∀ i (f : K), algebraMap K L f ∈ chartRing R x i)

include hs ht' hx0 hK

/-- **The highest line is a base point** of each lattice of rank one with base points that the torus
and the root vectors keep up to multiples. -/
theorem single_mem_baseLocus {E : Submodule R L}
    (hE : ∀ v ∈ insert (torusLie D.torus ((Int.castAddHom k).comp
        ((D.P.toLinearMap.flip r).toAddMonoidHom))) (Set.range D.rootDerivation),
      ∃ η, ∀ d ∈ E, v.conjugationField.etaleExtension L d + η * d ∈ E) {v : Fin d → k}
    (hv : v ∈ baseLocus R k x E) (hv0 : v ≠ 0) : Pi.single i₀ 1 ∈ baseLocus R k x E := by
  have hpm (f : R) : f ∈ maximalIdeal R ↔ p f = 0 := by
    rw [← eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective p fun c =>
      ⟨algebraMap k R c, p.commutes c⟩)]
    exact RingHom.mem_ker
  have hp0 (f : R) : f - algebraMap k R (p f) ∈ maximalIdeal R := by
    rw [hpm, map_sub, p.commutes]
    exact sub_self _
  -- the vector fields
  have : Algebra.FormallyEtale R L := .of_restrictScalars (R := H)
  have hξ (v : PointDerivation k H) (hv : v ∈ insert (torusLie D.torus ((Int.castAddHom k).comp
      ((D.P.toLinearMap.flip r).toAddMonoidHom))) (Set.range D.rootDerivation))
      (hvs : ∀ f, (D.tor s).toAlgHom (v.conjugationField f) = 0) :
      let ξ := v.conjugationField.etaleExtension L
      (∀ f : R, ∃ f' : R, ξ (algebraMap R L f) = algebraMap R L f') ∧
      (∀ f ∈ maximalIdeal R, ∃ f' ∈ maximalIdeal R, ξ (algebraMap R L f) = algebraMap R L f') ∧
      (∃ θ, ∀ j, ξ (x j) = ∑ l, PointDerivation.toForm k H v (c j l) • x l + θ * x j) ∧
      ∃ η, ∀ d ∈ E, ξ d + η * d ∈ E := by
    have hR (f : R) : v.conjugationField.etaleExtension L (algebraMap R L f) =
        algebraMap R L (v.conjugationField.etaleExtension R f) :=
      Derivation.etaleExtension_apply_algebraMap _ f
    exact ⟨fun f => ⟨_, hR f⟩, fun f _ => ⟨_, (hpm _).2
      (Derivation.apply_etaleExtension_eq_zero (fun f => (hp _).trans (hvs f)) f), hR f⟩,
      exists_etaleExtension_coordinates hb hr hD hc hχ hi₀ ht' ha hx v, hE v hv⟩
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv0
  obtain ⟨φ, hφ, hφx⟩ := exists_algHom_of_mem_baseLocus (fun f => ⟨p f, hp0 f⟩) hv hi (hx0 i)
  obtain ⟨n, V, g, e, hV, hg, he⟩ := exists_isFlagged_of_chartRing hb hr hD hc hχ hi₀ s p hp ht ha
    hx (hx0 i) (hK i) φ fun f => by
      have h := hφ _ (hp0 f)
      rwa [map_sub, map_sub, sub_eq_zero, ← IsScalarTower.algebraMap_apply, φ.commutes] at h
  have hsm (a : k) (f : R) : a • algebraMap R L f = algebraMap R L (a • f) :=
    (map_smul (IsScalarTower.toAlgHom k R L) a f).symm
  refine single_mem_of_isFlagged D hD b hr V hV hc hχ hi₀ hs
    (fun a v hv => smul_mem_baseLocus hv a) (fun j a hj v hv => ?_) (fun v hv a ha => ?_) hg ?_
  · obtain ⟨h1, h2, ⟨θ, h3⟩, η, h4⟩ := hξ _ (.inr ⟨j, rfl⟩)
      (D.apply_conjugationField_rootDerivation hj)
    obtain ⟨hA, hA'⟩ := D.mat_x_eq_exp hc j a
    rw [hA']
    refine exp_mulVec_mem_baseLocus (a • (D.rootDerivation j).conjugationField.etaleExtension L)
      (fun f => ?_) (fun f hf => ?_) (hA.smul a) (θ := a • θ) (η := a • η) (fun l => ?_)
      (fun f hf => ?_) hv
    · obtain ⟨f', hf'⟩ := h1 f
      exact ⟨a • f', by rw [Derivation.smul_apply, hf', hsm]⟩
    · obtain ⟨f', hf, hf'⟩ := h2 f hf
      exact ⟨a • f', Submodule.smul_of_tower_mem _ a hf, by rw [Derivation.smul_apply, hf', hsm]⟩
    · rw [Derivation.smul_apply, h3, smul_add, Finset.smul_sum, smul_mul_assoc]
      simp [smul_smul]
    · rw [Derivation.smul_apply, smul_mul_assoc, ← smul_add]
      exact Submodule.smul_of_tower_mem _ a (h4 f hf)
  · obtain ⟨h1, h2, ⟨θ, h3⟩, η, h4⟩ := hξ _ (.inl rfl) (apply_conjugationField_torusLie _ _ _)
    refine ite_mem_baseLocus _ h1 h2 (w := fun j => D.P.toLinearMap (χ j) r) (θ := θ)
      (fun j => (h3 j).trans ?_) h4 hv ha
    rw [Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)]
    · rw [toForm_torusLie, hχ, if_pos rfl, characterForm_single, one_mul]
      exact congrArg (· + _) (Int.cast_smul_eq_zsmul k _ _)
    · rw [toForm_torusLie, hχ, if_neg hl.symm, map_zero, zero_smul]
  · have h1 : (fun j => g.toAlgHom (c j i₀)) = (e / v i) • v := by
      ext j
      have h : x j / x i ∈ chartRing R x i := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [he j h, hφx, Pi.smul_apply, smul_eq_mul]
      ring
    exact h1 ▸ smul_mem_baseLocus hv _

/-- **The highest line** is a point of the family of flags above the point `s` of the torus. -/
theorem exists_algHom_chartRing : ∃ φ : chartRing R x i₀ →ₐ[k] k,
    (∀ f, φ (algebraMap R _ f) = p f) ∧
      ∀ j (h : x j / x i₀ ∈ chartRing R x i₀), φ ⟨_, h⟩ = if j = i₀ then 1 else 0 := by
  have hp0 (f : R) : f - algebraMap k R (p f) ∈ maximalIdeal R := by
    rw [← eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective p fun c =>
      ⟨algebraMap k R c, p.commutes c⟩), RingHom.mem_ker, map_sub, p.commutes]
    exact sub_self _
  have h : ¬baseLocus R k x (⊥ : Submodule R L) ⊆ {0} := fun h => by
    obtain ⟨n, hn⟩ := exists_pow_le_traceForms h
    refine pow_ne_zero n (hx0 i₀) ?_
    have h1 := hn (Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self i₀)) n)
    rwa [traceForms, Submodule.mul_bot, Submodule.mem_bot] at h1
  obtain ⟨v, hv, hv0⟩ := Set.not_subset.1 h
  have h1 := single_mem_baseLocus hb hr hD hc hχ hi₀ s p hp ht ha hx hs ht' hx0 hK
    (fun v _ => ⟨0, fun d hd => by
      rw [(Submodule.mem_bot R).1 hd, map_zero, mul_zero, add_zero]
      exact zero_mem _⟩) hv hv0
  obtain ⟨φ, hφ, hφx⟩ := exists_algHom_of_mem_baseLocus (fun f => ⟨p f, hp0 f⟩) h1 (i := i₀)
    (by simp) (hx0 i₀)
  refine ⟨φ, fun f => ?_, fun j h => ?_⟩
  · have h := hφ _ (hp0 f)
    rwa [map_sub, map_sub, sub_eq_zero, ← IsScalarTower.algebraMap_apply, φ.commutes] at h
  · rw [hφx, Pi.single_eq_same, div_one, Pi.single_apply]

/-- **Lattices with connections over the family of flags** are vector bundles near the fibre over
the point `s` of the torus, if they are free at the highest line. -/
theorem projective_span_of_connection {W κ : Type*} [AddCommGroup W] [Module R W] [Module L W]
    [IsScalarTower R L W] [Fintype κ] [DecidableEq κ] (B : Basis κ L W) {N : Submodule R W}
    (hN : N.FG)
    (hW : ∀ v ∈ insert (torusLie D.torus ((Int.castAddHom k).comp
        ((D.P.toLinearMap.flip r).toAddMonoidHom))) (Set.range D.rootDerivation),
      ∃ F : W →+ W, (∀ (f : L) w, F (f • w) = v.conjugationField.etaleExtension L f • w + f • F w) ∧
        ∀ w ∈ N, F w ∈ N)
    (hW₀ : ∀ φ : chartRing R x i₀ →ₐ[k] k, (∀ f, φ (algebraMap R _ f) = p f) →
      (∀ (j) (h : x j / x i₀ ∈ chartRing R x i₀), φ ⟨_, h⟩ = if j = i₀ then 1 else 0) →
        ∃ e : κ → W, (∀ j, e j ∈ N) ∧ B.det e ≠ 0 ∧ ∀ w ∈ N, ∃ f : chartRing R x i₀, φ f ≠ 0 ∧
          f • w ∈ Submodule.span (chartRing R x i₀) (Set.range e)) (i : Fin d) :
    Projective (chartRing R x i) (Submodule.span (chartRing R x i) (N : Set W)) := by
  have hp0 (f : R) : f - algebraMap k R (p f) ∈ maximalIdeal R := by
    rw [← eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective p fun c =>
      ⟨algebraMap k R c, p.commutes c⟩), RingHom.mem_ker, map_sub, p.commutes]
    exact sub_self _
  let E := Submodule.span R {d | ∃ v : κ → W, (∀ j, v j ∈ N) ∧ B.det v = d}
  suffices hE : baseLocus R k x E ⊆ {0} by
    obtain ⟨n, hn⟩ := exists_pow_le_traceForms hE
    exact projective_span_of_le_traceForms B hn (hx0 i)
  intro v hv
  by_contra hv0
  have : Algebra.FormallyEtale R L := .of_restrictScalars (R := H)
  have h := single_mem_baseLocus hb hr hD hc hχ hi₀ s p hp ht ha hx hs ht' hx0 hK (fun v hv => by
    obtain ⟨F, hF, hFN⟩ := hW v hv
    exact exists_apply_add_mul_mem B _
      (fun f => ⟨_, Derivation.etaleExtension_apply_algebraMap _ f⟩) F hF hFN) hv hv0
  -- the highest line is no base point
  have hi : (Pi.single i₀ 1 : Fin d → k) i₀ ≠ 0 := by simp
  have hk (f : R) : ∃ c : k, f - algebraMap k R c ∈ maximalIdeal R := ⟨p f, hp0 f⟩
  obtain ⟨φ, hφ, hφx⟩ := exists_algHom_of_mem_baseLocus hk h hi (hx0 i₀)
  obtain ⟨e, he, he', heN⟩ := hW₀ φ (fun f => by
    have h := hφ _ (hp0 f)
    rwa [map_sub, map_sub, sub_eq_zero, ← IsScalarTower.algebraMap_apply, φ.commutes] at h)
    fun j hj => by rw [hφx, Pi.single_eq_same, div_one, Pi.single_apply]
  exact notMem_baseLocus_of_free B hk hN (hx0 i₀) φ hφ hi hφx e he heN he' h

end StatementNotions.GenusOne
