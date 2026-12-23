/-
Two identifications with `U(g)⟦h⟧` that agree modulo `h` give conjugate operators.
-/
import Mathlib.Data.Finset.NoncommProd
import Canon.Lemmas.Hadic.FormalSeriesComplete
import Canon.Lemmas.Lie.Cabling.Contraction
import Canon.Lemmas.Lie.EnvelopingRigidity
import Canon.Lemmas.StrandChord.LieWeight.ColourTrace
import Canon.Lemmas.StrandChord.LieWeight.QuantumTrace
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Conjugate operators on tensor powers

Let `η` be a representation of `U(g)` and `P` an invertible series of operators on `V` that
carries `η ∘ f` to `η ∘ f'` for two maps into `U(g)⟦h⟧`.  The product of `P` in all the factors of
a tensor power commutes with the moves of the factors and carries the operators of `f` to those of
`f'`, on one factor and on two (`StrandChord.placeProd_conj_tensorEnd`).  By rigidity such a `P`
exists for two isomorphisms that agree modulo `h`, and it may be taken to commute with
given complete orthogonal idempotents that commute with the representation
(`StrandChord.exists_conj_tensorEnd_of_algEquiv`).
-/

open scoped TensorProduct
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace StrandChord

universe u v w

section Place

variable {k : Type u} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V] {ι : Type*}
  [DecidableEq ι]

variable (k V) in
/-- An operator of `V` in the factor `j`. -/
def placeEnd (j : ι) : Module.End k V →ₐ[k] Module.End k (⨂[k] (_ : ι), V) :=
  (tensorEnd (AlgHom.id k (Module.End k V))).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι => Module.End k V) j)

/-- An element in one factor acts in that factor. -/
theorem tensorEnd_factor {g : Type v} [LieRing g] [LieAlgebra k g]
    (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k V) (j : ι)
    (a : UniversalEnvelopingAlgebra k g) :
    tensorEnd η (factor k g j a) = placeEnd k V j (η a) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  show tensorEnd η (PiTensorProduct.tprod k (Pi.mulSingle j a)) (PiTensorProduct.tprod k v) =
    tensorEnd (AlgHom.id k _) (PiTensorProduct.tprod k (Pi.mulSingle j (η a)))
      (PiTensorProduct.tprod k v)
  rw [tensorEnd_tprod, tensorEnd_tprod]
  refine congrArg _ (funext fun i => ?_)
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [Pi.mulSingle_eq_of_ne h]

/-- Operators in different factors commute. -/
theorem commute_placeEnd {i j : ι} (h : i ≠ j) (a b : Module.End k V) :
    Commute (placeEnd k V i a) (placeEnd k V j b) :=
  ((Pi.mulSingle_commute (f := fun _ : ι => Module.End k V) h a b).map
    (PiTensorProduct.tprodMonoidHom k)).map (tensorEnd (AlgHom.id k (Module.End k V)))

/-- A move carries the factor `j` to the factor `σ j`. -/
theorem permEnd_mul_placeEnd (σ : Equiv.Perm ι) (j : ι) (a : Module.End k V) :
    permEnd σ * placeEnd k V j a = placeEnd k V (σ j) a * permEnd σ := by
  show permEnd σ * tensorEnd _ (PiTensorProduct.tprod k (Pi.mulSingle j a)) = _
  rw [permEnd_mul_tensorEnd, PiTensorProduct.reindex_tprod]
  refine congrArg (fun m => tensorEnd _ (PiTensorProduct.tprod k m) * permEnd σ)
    (funext fun i => ?_)
  rcases eq_or_ne (σ.symm i) j with h | h
  · subst h
    simp
  · simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h,
      Pi.mulSingle_eq_of_ne (fun e => h (σ.symm_apply_eq.mpr e))]

/-- The copies of an invertible series in different factors commute. -/
theorem pairwise_commute_placeEnd (P : (PowerSeries (Module.End k V))ˣ) (s : Finset ι) :
    (s : Set ι).Pairwise (Function.onFun Commute fun j =>
      Units.map (PowerSeries.map (placeEnd k V j).toRingHom).toMonoidHom P) :=
  fun _ _ _ _ h => Units.ext (PowerSeries.commute_map_map (commute_placeEnd h) P.val P.val)

variable [Fintype ι]

/-- The product of the copies of an invertible series in all the factors. -/
def placeProd (P : (PowerSeries (Module.End k V))ˣ) :
    (PowerSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ :=
  Finset.univ.noncommProd
    (fun j => Units.map (PowerSeries.map (placeEnd k V j).toRingHom).toMonoidHom P)
    (pairwise_commute_placeEnd P _)

/-- If `P` carries `x` to `x'`, the product carries `x` in the factor `j` to `x'` there. -/
theorem map_placeEnd_mul_placeProd {P : (PowerSeries (Module.End k V))ˣ}
    {x x' : PowerSeries (Module.End k V)} (hP : x' * P.val = P.val * x) (j : ι) :
    PowerSeries.map (placeEnd k V j).toRingHom x' * (placeProd P).val =
      (placeProd P).val * PowerSeries.map (placeEnd k V j).toRingHom x := by
  set f : ι → (PowerSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ := fun j =>
    Units.map (PowerSeries.map (placeEnd k V j).toRingHom).toMonoidHom P with hf
  have hsplit : placeProd P = f j *
      (Finset.univ.erase j).noncommProd f (pairwise_commute_placeEnd P _) :=
    (Finset.mul_noncommProd_erase _ (Finset.mem_univ j) f (pairwise_commute_placeEnd P _)).symm
  have hrest : Commute (PowerSeries.map (placeEnd k V j).toRingHom x)
      ((Finset.univ.erase j).noncommProd f (pairwise_commute_placeEnd P _)).val := by
    refine Finset.noncommProd_induction _ _ _
      (fun u : (PowerSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ =>
        Commute (PowerSeries.map (placeEnd k V j).toRingHom x) u.val)
      (fun a b ha hb => ha.mul_right hb) (Commute.one_right _) fun i hi => ?_
    show Commute _ (PowerSeries.map (placeEnd k V i).toRingHom P.val)
    exact PowerSeries.commute_map_map (commute_placeEnd (Finset.ne_of_mem_erase hi).symm) x P.val
  rw [hsplit, Units.val_mul, ← mul_assoc, mul_assoc (f j).val, ← hrest.eq, ← mul_assoc]
  refine congrArg (· * _) ?_
  show PowerSeries.map _ x' * PowerSeries.map _ P.val = PowerSeries.map _ P.val * PowerSeries.map _ x
  rw [← map_mul, hP, map_mul]

/-- The product commutes with the moves of the factors. -/
theorem commute_C_permEnd_placeProd (σ : Equiv.Perm ι) (P : (PowerSeries (Module.End k V))ˣ) :
    Commute (PowerSeries.C (permEnd (V := V) σ : Module.End k (⨂[k] (_ : ι), V)))
      (placeProd P).val := by
  set s : (PowerSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ :=
    ((PowerSeries.C (R := Module.End k (⨂[k] (_ : ι), V))).toMonoidHom.comp
      permEnd).toHomUnits σ
  have h : (MulAut.conj s).toMonoidHom (placeProd P) = placeProd P := by
    unfold placeProd
    rw [Finset.map_noncommProd]
    have e : ∀ j, (MulAut.conj s).toMonoidHom
        (Units.map (PowerSeries.map (placeEnd k V j).toRingHom).toMonoidHom P) =
        Units.map (PowerSeries.map (placeEnd k V (σ j)).toRingHom).toMonoidHom P := fun j => by
      show s * _ * s⁻¹ = _
      rw [mul_inv_eq_iff_eq_mul]
      refine Units.ext ?_
      show PowerSeries.C (permEnd σ) * PowerSeries.map _ P.val =
        PowerSeries.map _ P.val * PowerSeries.C (permEnd σ)
      ext1 d
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
        PowerSeries.coeff_map]
      exact permEnd_mul_placeEnd σ j _
    simp only [Finset.noncommProd]
    congr 1
    have hu : (Finset.univ : Finset ι).1.map σ = Finset.univ.1 :=
      congrArg Finset.val (Finset.map_univ_equiv σ)
    conv_rhs => rw [← hu, Multiset.map_map]
    exact Multiset.map_congr rfl fun j _ => e j
  have h' : s * placeProd P = placeProd P * s := mul_inv_eq_iff_eq_mul.mp h
  exact congrArg Units.val h'

/-- Operators on the factors commute with the product of a series that commutes with them. -/
theorem commute_C_colourEnd_placeProd {Q : ι → Module.End k V}
    (P : (PowerSeries (Module.End k V))ˣ) (hP : ∀ i, Commute (PowerSeries.C (Q i)) P.val) :
    Commute (PowerSeries.C (colourEnd Q)) (placeProd P).val := by
  refine Finset.noncommProd_induction _ _ _
    (fun u : (PowerSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ =>
      Commute (PowerSeries.C (colourEnd Q)) u.val)
    (fun a b ha hb => ha.mul_right hb) (Commute.one_right _) fun j _ => ?_
  refine PowerSeries.ext fun d => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, PowerSeries.coeff_map]
  have h := congrArg (PowerSeries.coeff d) (hP j).eq
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C] at h
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  show colourEnd Q (tensorEnd _ (PiTensorProduct.tprod k (Pi.mulSingle j _))
      (PiTensorProduct.tprod k v)) =
    tensorEnd _ (PiTensorProduct.tprod k (Pi.mulSingle j _))
      (colourEnd Q (PiTensorProduct.tprod k v))
  simp only [colourEnd, tensorEnd_tprod, AlgHom.coe_id, id_eq]
  refine congrArg _ (funext fun i => ?_)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Pi.mulSingle_eq_same]
    exact LinearMap.congr_fun h (v i)
  · simp [Pi.mulSingle_eq_of_ne hij]

end Place

section Conj

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {V : Type*}
  [AddCommGroup V] [Module k V] (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k V)
  {A : Type w} [Ring A] [Algebra (PowerSeries k) A]
  (f f' : A →ₐ[PowerSeries k] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Conjugate operators.**  If `P` carries `η ∘ f` to `η ∘ f'`, an invertible series that
commutes with the moves carries the operators of `f` to those of `f'`, on one factor and on
two. -/
theorem placeProd_conj_tensorEnd (P : (PowerSeries (Module.End k V))ˣ)
    (hP : ∀ a, PowerSeries.map η.toRingHom (Hadic.FormalSeries.toPowerSeries (f' a)) * P.val =
      P.val * PowerSeries.map η.toRingHom (Hadic.FormalSeries.toPowerSeries (f a))) :
    (∀ σ, Commute (PowerSeries.C (permEnd σ)) (placeProd (ι := ι) P).val) ∧
      (∀ a j, PowerSeries.map (tensorEnd η).toRingHom (PowerSeries.map (factor k g j).toRingHom
            (Hadic.FormalSeries.toPowerSeries (f' a))) * (placeProd (ι := ι) P).val =
          (placeProd (ι := ι) P).val * PowerSeries.map (tensorEnd η).toRingHom
            (PowerSeries.map (factor k g j).toRingHom
              (Hadic.FormalSeries.toPowerSeries (f a)))) ∧
      ∀ (e : ι → Option (Fin 2)) (p : Fin 2 → ι), (∀ c j, e c = some j ↔ c = p j) →
        ∀ Z : Hadic.completedTensor k A A,
          PowerSeries.map (tensorEnd η).toRingHom (PowerSeries.map (pull k g e).toRingHom
              (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
                (UniversalEnvelopingAlgebra k g) (Hadic.completedTensorMap k f' f' Z)))) *
                (placeProd (ι := ι) P).val =
            (placeProd (ι := ι) P).val * PowerSeries.map (tensorEnd η).toRingHom
              (PowerSeries.map (pull k g e).toRingHom
              (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
                (UniversalEnvelopingAlgebra k g) (Hadic.completedTensorMap k f f Z)))) := by
  have hone : ∀ a j, PowerSeries.map (tensorEnd η).toRingHom
        (PowerSeries.map (factor k g j).toRingHom (Hadic.FormalSeries.toPowerSeries (f' a))) *
          (placeProd (ι := ι) P).val =
      (placeProd P).val * PowerSeries.map (tensorEnd η).toRingHom
        (PowerSeries.map (factor k g j).toRingHom (Hadic.FormalSeries.toPowerSeries (f a))) := by
    intro a j
    have e : ∀ y, PowerSeries.map (tensorEnd η).toRingHom
        (PowerSeries.map (factor k g j).toRingHom y) =
        PowerSeries.map (placeEnd k V j).toRingHom (PowerSeries.map η.toRingHom y) := fun y => by
      ext1 d
      simp only [PowerSeries.coeff_map]
      exact tensorEnd_factor η j _
    rw [e, e]
    exact map_placeEnd_mul_placeProd (hP a) j
  refine ⟨fun σ => commute_C_permEnd_placeProd σ P, hone, fun e p he Z => ?_⟩
  let T := Hadic.FormalSeries.map ((tensorEnd η).comp (pull k g e))
  let G : (Hadic.FormalSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ :=
    Units.map (Hadic.FormalSeries.toPowerSeries).symm.toMonoidHom (placeProd P)
  let Φ : Hadic.completedTensor k A A →ₐ[PowerSeries k]
      Hadic.FormalSeries (Module.End k (⨂[k] (_ : ι), V)) :=
    T.comp ((Hadic.FormalSeries.tensorSquare k _).comp (Hadic.completedTensorMap k f f))
  let Φ' : Hadic.completedTensor k A A →ₐ[PowerSeries k]
      Hadic.FormalSeries (Module.End k (⨂[k] (_ : ι), V)) :=
    T.comp ((Hadic.FormalSeries.tensorSquare k _).comp (Hadic.completedTensorMap k f' f'))
  let Ψ : Hadic.completedTensor k A A →ₐ[PowerSeries k]
      Hadic.FormalSeries (Module.End k (⨂[k] (_ : ι), V)) :=
    AlgHom.ofLinearMap
      (LinearMap.mulRight (PowerSeries k) G⁻¹.val ∘ₗ LinearMap.mulLeft (PowerSeries k) G.val ∘ₗ
        Φ.toLinearMap)
      (by simp) (fun a b => by simp [mul_assoc])
  have hleg : ∀ (y : PowerSeries (UniversalEnvelopingAlgebra k g)) (i : Fin 2),
      PowerSeries.map ((tensorEnd η).comp (pull k g e)).toRingHom
          (PowerSeries.map (factor k g i).toRingHom y) =
        PowerSeries.map (tensorEnd η).toRingHom (PowerSeries.map (factor k g (p i)).toRingHom y) :=
    fun y i => by
      rw [← map_pull_factor e i (p i) (fun c => he c i) y]
      ext1 d
      simp only [PowerSeries.coeff_map]
      rfl
  have key : ∀ x y, Φ' (Hadic.tmul k x y) = G.val * Φ (Hadic.tmul k x y) * G⁻¹.val := by
    intro x y
    rw [Units.eq_mul_inv_iff_mul_eq]
    apply Hadic.FormalSeries.toPowerSeries.injective
    simp only [Φ, Φ', T, AlgHom.comp_apply, Hadic.completedTensorMap_tmul,
      Hadic.FormalSeries.tensorSquare, Hadic.FormalSeries.tensorLift_tmul, map_mul,
      Hadic.FormalSeries.toPowerSeries_map]
    show PowerSeries.map ((tensorEnd η).comp (pull k g e)).toRingHom
          (PowerSeries.map (factor k g (0 : Fin 2)).toRingHom _) *
        PowerSeries.map ((tensorEnd η).comp (pull k g e)).toRingHom
          (PowerSeries.map (factor k g (1 : Fin 2)).toRingHom _) * (placeProd P).val =
      (placeProd P).val * (PowerSeries.map ((tensorEnd η).comp (pull k g e)).toRingHom
          (PowerSeries.map (factor k g (0 : Fin 2)).toRingHom _) *
        PowerSeries.map ((tensorEnd η).comp (pull k g e)).toRingHom
          (PowerSeries.map (factor k g (1 : Fin 2)).toRingHom _))
    rw [hleg, hleg, hleg, hleg, mul_assoc, hone, ← mul_assoc, hone, mul_assoc]
  have h : Φ' = Ψ := Hadic.completedTensor_algHom_ext k
    (fun a => by rw [Hadic.inl_apply]; exact key a 1) (fun b => by rw [Hadic.inr_apply]; exact key 1 b)
  have hZ : Φ' Z * G.val = G.val * Φ Z := by
    rw [h]
    simp [Ψ, mul_assoc]
  have e' : ∀ y : Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.toPowerSeries (T y) = PowerSeries.map (tensorEnd η).toRingHom
        (PowerSeries.map (pull k g e).toRingHom (Hadic.FormalSeries.toPowerSeries y)) := fun y => by
    rw [Hadic.FormalSeries.toPowerSeries_map]
    ext1 d
    simp only [PowerSeries.coeff_map]
    rfl
  have := congrArg Hadic.FormalSeries.toPowerSeries hZ
  rw [map_mul, map_mul] at this
  simp only [Φ, Φ', AlgHom.comp_apply, e'] at this
  exact this

end Conj

section Compression

variable {M : Type*} [Ring M] {J : Type*} [Fintype J] {p : J → M}

/-- A series that carries `x` to `x'`, with constant term `1`, may be replaced by one that also
commutes with complete orthogonal idempotents commuting with all `x` and `x'`. -/
theorem exists_unit_commute_idempotents (hp : CompleteOrthogonalIdempotents p) {α : Type*}
    {x x' : α → PowerSeries M} (hx : ∀ a j, Commute (x a) (PowerSeries.C (p j)))
    (hx' : ∀ a j, Commute (x' a) (PowerSeries.C (p j))) {P : PowerSeries M}
    (hP0 : PowerSeries.constantCoeff P = 1) (hP : ∀ a, x' a * P = P * x a) :
    ∃ F : (PowerSeries M)ˣ, (∀ a, x' a * F.val = F.val * x a) ∧
      ∀ j, Commute (PowerSeries.C (p j)) F.val := by
  classical
  set c : J → PowerSeries M := fun j => PowerSeries.C (p j)
  have hc : CompleteOrthogonalIdempotents c := hp.map PowerSeries.C
  have h0 : PowerSeries.constantCoeff (∑ j, c j * P * c j) = 1 := by
    simp only [map_sum, map_mul, c, PowerSeries.constantCoeff_C, hP0, mul_one]
    rw [Finset.sum_congr rfl fun j _ => (hp.idem j).eq, hp.complete]
  obtain ⟨F, hF⟩ := PowerSeries.isUnit_iff_constantCoeff.2 (h0 ▸ isUnit_one)
  refine ⟨F, fun a => ?_, fun j => ?_⟩
  · rw [hF, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_assoc, (hx' a j).eq, mul_assoc (c j), hP, mul_assoc (c j) _ (c j),
      mul_assoc P, (hx a j).eq, ← mul_assoc, ← mul_assoc]
  · show c j * F.val = F.val * c j
    rw [hF, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j, Finset.sum_eq_single j]
    · rw [← mul_assoc, ← mul_assoc, (hc.idem j).eq, mul_assoc (c j * P), (hc.idem j).eq]
    · exact fun i _ hi => by rw [mul_assoc (c i * P), hc.ortho hi, mul_zero]
    · simp
    · exact fun i _ hi => by rw [← mul_assoc, ← mul_assoc, hc.ortho hi.symm, zero_mul, zero_mul]
    · simp

end Compression

section Lifts

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [Module.Finite k g] [LieAlgebra.IsKilling k g] {V : Type*} [AddCommGroup V] [Module k V]
  [Module.Finite k V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Type w} [Ring A] [Algebra (PowerSeries k) A]

/-- **Two lifts give conjugate operators.**  For two isomorphisms onto `U(g)⟦h⟧` that agree
modulo `h` an invertible series commutes with the moves and with the colourings of the factors
by given idempotents commuting with `ρ`, and carries the operators of the one to those of the
other. -/
theorem exists_conj_tensorEnd_of_algEquiv (ρ : g →ₗ⁅k⁆ Module.End k V) {J : Type*} [Fintype J]
    {p : J → Module.End k V} (hp : CompleteOrthogonalIdempotents p)
    (hρp : ∀ a j, Commute (lift k ρ a) (p j))
    (ψ ψ' : A ≃ₐ[PowerSeries k] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (h : ∀ a, PowerSeries.constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ a)) =
      PowerSeries.constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ' a))) :
    ∃ G : (PowerSeries (Module.End k (⨂[k] (_ : ι), V)))ˣ,
      (∀ σ, Commute (PowerSeries.C (permEnd σ)) G.val) ∧
      (∀ col : ι → J, Commute (PowerSeries.C (colourEnd fun i => p (col i))) G.val) ∧
      (∀ a j, PowerSeries.map (tensorEnd (lift k ρ)).toRingHom
            (PowerSeries.map (factor k g j).toRingHom
              (Hadic.FormalSeries.toPowerSeries (ψ' a))) * G.val =
          G.val * PowerSeries.map (tensorEnd (lift k ρ)).toRingHom
            (PowerSeries.map (factor k g j).toRingHom
              (Hadic.FormalSeries.toPowerSeries (ψ a)))) ∧
      ∀ (e : ι → Option (Fin 2)) (p : Fin 2 → ι), (∀ c j, e c = some j ↔ c = p j) →
        ∀ Z : Hadic.completedTensor k A A,
          PowerSeries.map (tensorEnd (lift k ρ)).toRingHom (PowerSeries.map (pull k g e).toRingHom
              (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
                (UniversalEnvelopingAlgebra k g)
                (Hadic.completedTensorMap k ψ'.toAlgHom ψ'.toAlgHom Z)))) * G.val =
            G.val * PowerSeries.map (tensorEnd (lift k ρ)).toRingHom
              (PowerSeries.map (pull k g e).toRingHom
              (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
                (UniversalEnvelopingAlgebra k g)
                (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom Z)))) := by
  obtain ⟨P, hP0, hP⟩ := exists_unit_conj_comp_algEquiv ρ ψ ψ' h
  have hcomm : ∀ (z : PowerSeries (UniversalEnvelopingAlgebra k g)) j,
      Commute (PowerSeries.map (lift k ρ).toRingHom z) (PowerSeries.C (p j)) := fun z j =>
    PowerSeries.ext fun d => by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
      exact (hρp _ j).eq
  obtain ⟨F, hF, hFp⟩ := exists_unit_commute_idempotents hp
    (x := fun a => PowerSeries.map (lift k ρ).toRingHom (Hadic.FormalSeries.toPowerSeries (ψ a)))
    (x' := fun a => PowerSeries.map (lift k ρ).toRingHom (Hadic.FormalSeries.toPowerSeries (ψ' a)))
    (fun _ => hcomm _) (fun _ => hcomm _) hP0 fun a => by
      have ha := congrArg Hadic.FormalSeries.toPowerSeries (hP a)
      rw [map_mul, map_mul, Hadic.FormalSeries.toPowerSeries_map,
        Hadic.FormalSeries.toPowerSeries_map] at ha
      exact ha
  obtain ⟨h1, h2, h3⟩ :=
    placeProd_conj_tensorEnd (ι := ι) (lift k ρ) ψ.toAlgHom ψ'.toAlgHom F hF
  exact ⟨placeProd F, h1, fun col => commute_C_colourEnd_placeProd F fun i => hFp (col i), h2, h3⟩

end Lifts

end StrandChord

end
