/-
Highest vectors over the roots of a point of the torus.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeCentral
import Canon.Lemmas.QuantumGroup.DCK.LatticeCentreHom
import Canon.Lemmas.QuantumGroup.DCK.VermaModule
import Canon.Lemmas.StatementNotions.GenusOne.AdditiveFunctions
import Canon.Lemmas.StatementNotions.GenusOne.BlockPoints
import Canon.Lemmas.StatementNotions.GenusOne.BlockVector
import Canon.Lemmas.StatementNotions.GenusOne.HighestTrace
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# Highest vectors over the roots of a point of the torus

At a primitive `l`-th root of unity the `l`-th roots of a point of the torus are highest weights of
modules of the quantum group over this point.  The quantum traces multiply the highest vector by the
values of the characters at the root.  So the blocks over the point do not vanish in its fibre.

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_highestVector`
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.tmul_single_notMem`: no block is zero.
-/

open ChainFactorization Module QuantumGroup StatementNotions.SmallHopf TensorProduct
open FurtherNotions.QuantumGroup.ReductiveDatum

noncomputable section

namespace StatementNotions.GenusOne

/-- Roots of a point of a torus as highest weights. -/
private theorem exists_highestWeight {Λ M : Type*} [AddCommGroup Λ] [CommGroup M] {l : ℕ}
    (hodd : Odd l) {q : M} (hq : q ^ l = 1) {c t : Multiplicative Λ →* M} (hc : c ^ l * t ^ 2 = 1)
    (μ : Λ →+ ℤ) : ∃ d : Multiplicative Λ →* M, d ^ l = t ∧
      ∀ x, d (.ofAdd (-(2 • x))) = q ^ μ x * c (.ofAdd x) := by
  obtain ⟨m, rfl⟩ := hodd
  let e : Multiplicative Λ →* M := (zpowersHom M q).comp μ.toMultiplicative * c
  have he x : e (.ofAdd x) = q ^ μ x * c (.ofAdd x) := rfl
  have h1 (x : Multiplicative Λ) : c x ^ (2 * m + 1) * t x ^ 2 = 1 := DFunLike.congr_fun hc x
  have h2 (x : Multiplicative Λ) : e x ^ (2 * m + 1) = c x ^ (2 * m + 1) := by
    change (q ^ μ x.toAdd * c x) ^ (2 * m + 1) = _
    rw [mul_pow, ← zpow_natCast (q ^ _), ← zpow_mul, mul_comm (μ _), zpow_mul, zpow_natCast, hq,
      one_zpow, one_mul]
  refine ⟨t * e ^ m, MonoidHom.ext fun x => ?_, fun x => ?_⟩
  · change (t x * e x ^ m) ^ (2 * m + 1) = t x
    rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, h2, pow_succ, pow_mul, mul_right_comm, ← mul_pow,
      mul_comm (t x ^ 2), h1, one_pow, one_mul]
  · rw [← he, ofAdd_neg, map_inv, ofAdd_nsmul, map_pow, inv_eq_iff_mul_eq_one]
    change (t _ * e _ ^ m) ^ 2 * e _ = 1
    rw [mul_pow, ← pow_mul, mul_comm m, mul_assoc, ← pow_succ, h2, mul_comm, h1]

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q} {l : ℕ} {w : List I}

/-- Linear maps on the invariant functions are equal if they agree on the characters. -/
theorem linearMap_ext_repCharacter (q : ℂˣ) {M : Type*} [AddCommGroup M] [Module ℂ M]
    {F F' : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₗ[ℂ] M}
    (h : ∀ V : FreeLusztigRep G ℂ q, F ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      F' ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩) : F = F' := by
  ext f
  obtain ⟨c, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (mem_span_repCharacter q (mem_torusInvariants_iff.1 f.2))
  have hf' : f = c.sum fun V a => a • ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ :=
    Subtype.ext (by rw [← hf]; simp [Finsupp.sum])
  rw [hf', map_finsuppSum, map_finsuppSum]
  exact Finset.sum_congr rfl fun V _ => by simp only [map_smul, h]

/-- **A highest vector over each root of a point of the torus**: over an algebra `A` over the
`l`-centre `Z` on which the `l`-th powers of the positive root vectors vanish, a point `κ` of the
torus with a suitable `l`-th power gives a baby Verma module. -/
theorem HalfRMatrix.IsRMatrix.exists_highestVector (hP : P.IsRMatrix) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (G.cartan.d i)) (hq : IsPrimitiveRoot (q : ℂ) l)
    (hg : Uq.IsGoodValue G.cartan q) (hw : G.cartan.IsLongestWord w) {Z : Type*} [CommRing Z]
    [Algebra ℂ Z] [Algebra Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        Uq.latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (l • p)))
    {A : Type} [CommRing A] [Algebra ℂ A] {χ : Z →ₐ[ℂ] A}
    (hE : ∀ z r, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      Uq.latticeSpecialization.ofRootLattice _
        (Uq.deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ l → χ z = 0)
    {κ : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] A}
    (hκ : ∀ z x, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      Uq.latticeSpecialization.K ℂ _ q (2 • l • x) → χ z = κ (.single (-x) 1) ^ l) (μ : Λ →+ ℤ) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module A Y) (_ : Module ℂ Y) (_ : IsScalarTower ℂ A Y)
      (π : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End A Y) (c : Multiplicative Λ →* A)
      (v : Y) (e : Basis (Fin w.length → Fin l) A Y),
      (∀ i, π (Uq.latticeSpecialization.E ℂ _ q i) v = 0) ∧
      (∀ x, π (Uq.latticeSpecialization.K ℂ _ q x) v = c (.ofAdd x) • v) ∧
      (∀ z x, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
        Uq.latticeSpecialization.K ℂ _ q (l • x) → χ z = c (.ofAdd x) ^ l) ∧
      (∀ x, c (.ofAdd (-(2 • x))) = algebraMap ℂ A (q ^ μ x : ℂˣ) * κ (.single x 1)) ∧
      (∀ a, e a = π (Uq.latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw
        (fun r => a r, 0, 0)) v) ∧
      (∀ z, π (algebraMap Z _ z) = algebraMap A _ (χ z)) ∧
      ∀ V, π (entriesOf (P.matrix V) (quantumTrace μ V)) v = κ (repCharacter V) • v := by
  have : NeZero l := ⟨by omega⟩
  let U := Uq.latticeSpecialization ℂ G.weightDatum q
  have hR := injective_rootSum_weightDatum G
  obtain ⟨b, hb⟩ := Uq.latticeSpecialization.exists_basis_monomial (R := G.weightDatum)
    G.isFiniteType hg hw hR
  have H := Uq.latticeSpecialization.isCentralLattice_monomial G.isFiniteType hl hodd hd hq hg hw
    (finBasis ℤ Λ) hR b hb
  obtain ⟨g, hg', hig, hgK, hgE, -⟩ :=
    Uq.latticeSpecialization.exists_centralHom hb H hZ hZ'
  have hφ a x b' (hb' : b' ≠ 0) : χ.comp g (.single (a, x, b') 1) = 0 :=
    Uq.latticeSpecialization.apply_single_eq_zero (fun r => hE _ r (hgE r)) a x hb'
  -- the highest weight
  let t : Multiplicative Λ →* Aˣ := MonoidHom.toHomUnits
    { toFun x := χ (g (.single (0, x.toAdd, 0) 1))
      map_one' := by
        change χ (g (.single 0 1)) = 1
        rw [← AddMonoidAlgebra.one_def, map_one, map_one]
      map_mul' x y := by
        rw [← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
        simp }
  let c : Multiplicative Λ →* Aˣ := MonoidHom.toHomUnits
    ((κ : AddMonoidAlgebra ℂ Λ →* A).comp (AddMonoidAlgebra.of ℂ Λ))
  have hc : c ^ l * t ^ 2 = 1 := MonoidHom.ext fun x => Units.ext <| by
    have h1 : t (.ofAdd (2 • -x.toAdd)) = c x ^ l := Units.ext <| by
      have h2 := hκ _ (-x.toAdd) ((hgK _).trans (by rw [smul_comm l 2]))
      rwa [neg_neg] at h2
    change ((c x ^ l * t x ^ 2 : Aˣ) : A) = 1
    rw [← h1, ← map_pow, ← map_mul, ← Units.val_one]
    congr 1
    refine (congrArg t ?_).trans (map_one t)
    change 2 • -x.toAdd + 2 • x.toAdd = 0
    rw [← smul_add, neg_add_cancel, smul_zero]
  obtain ⟨d, hd', hd⟩ := exists_highestWeight hodd (q := Units.map (algebraMap ℂ A : ℂ →* A) q)
    (by rw [← map_pow, IsPrimitiveRoot.coe_units_iff.1 hq |>.pow_eq_one, map_one]) hc μ
  replace hd' x : χ (g (.single (0, x, 0) 1)) = (Units.coeHom A).comp d (.ofAdd x) ^ l := by
    have h1 := congrArg Units.val (DFunLike.congr_fun hd' (.ofAdd x))
    exact h1.symm
  obtain ⟨Y, i1, i2, i3, i4, π, v, e, hπE, hπK, hπ, he⟩ :=
    Uq.latticeSpecialization.exists_vermaModule G.isFiniteType hl hg hw b hb H (χ.comp g) hφ
      ((Units.coeHom A).comp d) hd'
  have hc' x : (Units.coeHom A).comp d (.ofAdd (-(2 • x))) =
      algebraMap ℂ A (q ^ μ x : ℂˣ) * κ (.single x 1) := by
    refine (congrArg Units.val (hd x)).trans ?_
    rw [← map_zpow]
    rfl
  refine ⟨Y, i1, i2, i3, i4, π, _, v, e, hπE, hπK, fun z x hz => ?_, hc', he, fun z => ?_,
    fun V => ?_⟩
  · rw [← hd', hZ (hz.trans (hgK x).symm)]
  · obtain ⟨f, rfl⟩ := hg' z
    rw [hig]
    exact hπ f
  · rw [hP.apply_quantumTrace_matrix hπE hπK]
    congr 1
    refine (finsum_congr fun x => ?_).trans ((finsum_eq_sum_of_support_subset (s :=
      (repCharacter V).coeff.support) (fun x => κ (.single x ((repCharacter V).coeff x)))
        fun x hx => ?_).trans ?_)
    · rw [hc', coeff_repCharacter, ← mul_assoc, ← map_mul, mul_assoc, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, mul_one, ← Algebra.smul_def, ← map_smul,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    · refine Finsupp.mem_support_iff.2 fun h => hx ?_
      simp [h]
    · rw [← map_sum]
      exact congrArg κ (AddMonoidAlgebra.sum_coeff_single _)

/-- **No block is zero** over a point of the torus. -/
theorem HalfRMatrix.IsRMatrix.tmul_single_notMem (hP : P.IsRMatrix) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (G.cartan.d i)) (hq : IsPrimitiveRoot (q : ℂ) l)
    (hg : Uq.IsGoodValue G.cartan q) (hw : G.cartan.IsLongestWord w) {Z : Type*} [CommRing Z]
    [Algebra ℂ Z] [Algebra Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        Uq.latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (l • p)))
    -- the point
    {R S : Type*} [CommRing R] [Algebra ℂ R] [Algebra Z R] [IsScalarTower ℂ Z R] [CommRing S]
    [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S] {ε : S →ₐ[ℂ] ℂ}
    (hE : ∀ z r, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      Uq.latticeSpecialization.ofRootLattice _
        (Uq.deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ l →
      ε (algebraMap R S (algebraMap Z R z)) = 0)
    {t : Multiplicative Λ →* ℂˣ}
    (ht : ∀ z x, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      Uq.latticeSpecialization.K ℂ _ q (l • x) →
      ε (algebraMap R S (algebraMap Z R z)) = t (.ofAdd x))
    -- the blocks
    [Finite (Subgroup.closure (Set.range (rootDatum G).reflection))] {m : ℕ} (hm : m ≠ 0)
    {s : Multiplicative Λ →* ℂˣ} (hs : s * t ^ 2 = 1) {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : ι → Multiplicative Λ →* ℂˣ} (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ Subgroup.closure (Set.range (rootDatum G).reflection),
      movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ Subgroup.closure (Set.range (rootDatum G).reflection),
      movePoint w (c i) = d)
    {κ : stableGerms (Subgroup.closure (Set.range (rootDatum G).reflection)) s →+* R} {μ : Λ →+ ℤ}
    {h : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₐ[ℂ]
      Uq.latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V, h ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (P.matrix V) (quantumTrace μ V))
    {γ : (∀ i, stableGerms (Subgroup.closure (Set.range (rootDatum G).reflection)) (c i)) →+*
      Subring.center (R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q)}
    (hγκ : ∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le _ (hc i)) y :
      R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q) = κ y ⊗ₜ 1)
    (hγh : ∀ f, (γ fun i => expandInvariants _ (c i) m f :
      R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q) = 1 ⊗ₜ h f) (i : ι) :
    1 ⊗ₜ (γ (Pi.single i 1) : R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q) ∉
      RingHom.ker ε • (⊤ : Submodule S
        (S ⊗[R] (R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q))) := by
  let χ : R →ₐ[ℂ] ℂ := ε.comp (IsScalarTower.toAlgHom ℂ R S)
  have : NeZero l := ⟨by omega⟩
  have hs' (x) : s x = (t x ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (DFunLike.congr_fun hs x)
  obtain ⟨Y, _, i1, i2, i3, π, _, v, e, -, -, -, -, he, hπ, hπ'⟩ :=
    hP.exists_highestVector hl hodd hd hq hg hw hZ hZ' (χ := χ.comp (IsScalarTower.toAlgHom ℂ Z R))
      hE (κ := torusValue (c i)) (fun z x hz => by
        refine (ht z (2 • x) (hz.trans (by rw [smul_comm l 2]))).trans ?_
        rw [torusValue_single, one_mul, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hc, hs',
          ofAdd_neg, map_inv, inv_pow, inv_inv, ofAdd_nsmul, map_pow]) μ
  obtain rfl : i1 = i2 := Module.ext' _ _ fun r y => by
    have h := i3.smul_assoc r 1 y
    rw [smul_eq_mul, mul_one] at h
    exact h.trans (congrArg _ (i1.one_smul y))
  have hv : v ≠ 0 := fun h => e.ne_zero 0 (by rw [he, h, map_zero])
  -- the vector in a module over `R`
  let U := Uq.latticeSpecialization ℂ G.weightDatum q
  let _ : Algebra Z (End ℂ Y) := ((algebraMap ℂ (End ℂ Y)).comp
    (χ.toRingHom.comp (algebraMap Z R))).toAlgebra' fun z x =>
      Algebra.commutes (χ (algebraMap Z R z)) x
  let f : R →ₐ[Z] End ℂ Y :=
    { (algebraMap ℂ (End ℂ Y)).comp χ.toRingHom with commutes' := fun _ => rfl }
  let g : U →ₐ[Z] End ℂ Y := { π.toRingHom with commutes' := hπ }
  have hfg r u : Commute (f r) (g u) := Algebra.commutes (χ r) (π u)
  let σ := Algebra.TensorProduct.lift f g hfg
  let _ : Module (R ⊗[Z] U) Y := Module.compHom Y σ.toRingHom
  have : SMulCommClass (R ⊗[Z] U) ℂ Y := ⟨fun a r y => (σ a).map_smul r y⟩
  have hσ r u : (r ⊗ₜ u : R ⊗[Z] U) • v = χ r • π u v :=
    DFunLike.congr_fun (Algebra.TensorProduct.lift_tmul f g hfg r u) v
  have hhv (f : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection))) :
      π (h f) v = torusValue (c i) f.1 • v :=
    LinearMap.congr_fun (linearMap_ext_repCharacter q
      (F := LinearMap.applyₗ v ∘ₗ π.toLinearMap ∘ₗ h.toLinearMap)
      (F' := ((torusValue (c i)).comp (torusInvariants ℂ _).val).toLinearMap.smulRight v) fun V =>
        (congrArg (π · v) (hh V)).trans (hπ' V)) f
  obtain ⟨φ, hφ⟩ := exists_ringHom_smul_eq (Nat.ne_zero_of_lt hl) hm hc hinj hsurj
    (fun a ha => (smul_eq_zero.1 ha).resolve_right hv) ((Subring.subtype _).comp γ)
    (fun y => ⟨χ (κ y), by
      change (γ _ : R ⊗[Z] U) • v = _
      rw [hγκ, hσ, map_one, Module.End.one_apply]⟩)
    fun f => ⟨torusValue (c i) f.1, by
      change (γ _ : R ⊗[Z] U) • v = _
      rw [hγh, hσ, map_one, one_smul, hhv]⟩
  have h1 : φ (Pi.single i 1) = 1 := apply_single_eq_one hinj φ fun f => by
    have h2 := hφ fun j => expandInvariants _ (c j) m f
    change (γ _ : R ⊗[Z] U) • v = _ at h2
    rw [hγh, hσ, map_one, one_smul, hhv] at h2
    exact (smul_left_injective ℂ hv h2).symm
  intro h2
  let Φ : S ⊗[R] (R ⊗[Z] U) →+ Y := TensorProduct.liftAddHom
    { toFun s :=
        { toFun a := ε s • a • v, map_zero' := by simp, map_add' a b := by simp [add_smul] }
      map_zero' := by ext; simp
      map_add' s s' := by ext; simp [add_smul] } fun r s a => by
    have h3 : σ (r ⊗ₜ 1) = f r := by rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    change ε (r • s) • a • v = ε s • (r • a) • v
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_comm, mul_smul, mul_smul]
    exact congrArg (ε s • ·) (DFunLike.congr_fun h3 (a • v)).symm
  have h3 : Φ (1 ⊗ₜ (γ (Pi.single i 1) : R ⊗[Z] U)) = 0 := by
    refine Submodule.smul_induction_on h2 (fun s hs x h => ?_) fun x y hx hy => by
      rw [map_add, hx, hy, add_zero]
    clear h
    induction x with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]
    | tmul s' a =>
      change ε (s * s') • a • v = 0
      rw [map_mul, RingHom.mem_ker.1 hs, zero_mul, zero_smul]
  refine hv ?_
  have h4 := hφ (Pi.single i 1)
  rw [h1, one_smul] at h4
  rw [← h4]
  refine .trans ?_ h3
  change _ = ε 1 • _ • v
  rw [map_one, one_smul]
  rfl

end StatementNotions.GenusOne
