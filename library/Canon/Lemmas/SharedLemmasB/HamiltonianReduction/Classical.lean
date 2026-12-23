/-
The classical Hamiltonian reduction as a quantum Hamiltonian reduction.
-/
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Lemmas.SharedLemmasB.HamiltonianReduction.Coend
import Canon.Lemmas.CoendAlgebra.InvariantProduct
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.PrTensor.TwistedRep

/-!
# Classical and quantum Hamiltonian reduction

Let a finite group `G` act on an affine scheme `X` with an equivariant map `μ : X → G`, and let
`z` be a central element of `G`.  The quantum Hamiltonian reduction of the algebra of functions
on `X`, formed in the category of representations of `G`, is the algebra of functions on the
classical Hamiltonian reduction `μ⁻¹(z) / G`.

## Main results

* `SharedLemmasB.HamiltonianReduction.isHamiltonianReduction_hamiltonianReductionRing`: the
  functions on the classical reduction are a quantum Hamiltonian reduction.
* `SharedLemmasB.HamiltonianReduction.isHamiltonianReduction_iff`: they are the only one, up to
  isomorphism.
* `SharedLemmasB.HamiltonianReduction.nonempty_hamiltonianReduction_iso`: the classical reduction
  is the spectrum of the quantum one.
-/

open CategoryTheory Limits MonoidalCategory MonObj CoendAlgebraLemmas
open scoped TensorProduct

noncomputable section

namespace SharedLemmasB.HamiltonianReduction

variable {k : Type} [Field k] {G : Type} [Group G]

instance (X : Action (ModuleCat.{0} k) G) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (PrTensorLemmas.isPrTensor_action k G).preservesColimits_tensorLeft X

instance (X : Action (ModuleCat.{0} k) G) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  (PrTensorLemmas.isPrTensor_action k G).preservesColimits_tensorRight X

variable {A : Type} [CommRing A] [Algebra k A] [MulSemiringAction G A] [SMulCommClass G k A]

variable (k G A) in
/-- A commutative algebra on which the group acts, as an algebra in the representations. -/
def algebraRep : Mon (Action (ModuleCat.{0} k) G) where
  X :=
    { V := ModuleCat.of k A
      ρ :=
        { toFun := fun g => ModuleCat.ofHom (DistribSMul.toLinearMap k A g)
          map_one' := ModuleCat.hom_ext (LinearMap.ext fun a => one_smul G a)
          map_mul' := fun g h => ModuleCat.hom_ext (LinearMap.ext fun a => mul_smul g h a) } }
  mon :=
    { one := ⟨ModuleCat.ofHom (Algebra.linearMap k A), fun g => ModuleCat.hom_ext
        (LinearMap.ext_ring (by
          change algebraMap k A 1 = g • algebraMap k A 1
          rw [map_one, smul_one]))⟩
      mul := ⟨ModuleCat.ofHom (LinearMap.mul' k A), fun g => ModuleCat.hom_ext
        (TensorProduct.ext' fun a b => (smul_mul' g a b).symm)⟩
      one_mul := Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun (a : k) (b : A) =>
        (Algebra.smul_def a b).symm))
      mul_one := Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun (b : A) (a : k) => by
        change b * algebraMap k A a = a • b
        rw [Algebra.smul_def, mul_comm]))
      mul_assoc := Action.Hom.ext (ModuleCat.hom_ext
        (TensorProduct.ext_threefold fun a b c => _root_.mul_assoc (a : A) b c)) }

/-- A map of algebras out of the coend algebra into a commutative algebra is a quantum moment
map. -/
theorem isQuantumMomentMap [Finite G] (φ : (groupCoend k G).toMon ⟶ algebraRep k G A) :
    (groupCoend k G).IsQuantumMomentMap φ.hom := by
  refine ⟨IsMonHom.one_hom φ.hom, IsMonHom.mul_hom φ.hom, fun V _ => ?_⟩
  refine Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun a =>
    TensorProduct.ext' fun ξ v => ?_)))
  exact @_root_.mul_comm A _ a _

variable (m : (G → k) →ₐ[k] A) (hm : ∀ (g : G) (f : G → k), m (fun x => f (g⁻¹ * x * g)) = g • m f)

/-- An equivariant comoment map, as a map of algebras in the representations. -/
def momentHom [Finite G] : (groupCoend k G).toMon ⟶ algebraRep k G A :=
  let f : functionRep k G ⟶ (algebraRep k G A).X :=
    ⟨ModuleCat.ofHom m.toLinearMap, fun g => ModuleCat.hom_ext (LinearMap.ext fun f => hm g f)⟩
  Mon.Hom.mk' (M := (groupCoend k G).toMon) f
    (Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring (by
      change m ((1 : k) • 1) = algebraMap k A 1
      rw [one_smul, map_one, map_one]))))
    (Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext'
      fun f f' : G → k => map_mul m f f')))

/-- The value at a central element, as a map of algebras in the representations. -/
def valueHom [Finite G] {z : G} (hz : ∀ g : G, g⁻¹ * z * g = z) :
    (groupCoend k G).toMon ⟶ Mon.trivial (Action (ModuleCat.{0} k) G) :=
  let f : functionRep k G ⟶ 𝟙_ (Action (ModuleCat.{0} k) G) :=
    ⟨ModuleCat.ofHom (LinearMap.proj z), fun g => ModuleCat.hom_ext
      (LinearMap.ext fun f : G → k => congrArg f (hz g))⟩
  Mon.Hom.mk' (M := (groupCoend k G).toMon) f
    (Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring (by
      change (1 : k) • ((1 : G → k) z) = (1 : k)
      exact one_smul k _))))
    (Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun f f' => rfl)))

section Quotient

variable {m} {z : G} (hz : ∀ g : G, g⁻¹ * z * g = z)

variable (m z) in
/-- The ideal of the functions which vanish on the preimage of `z`. -/
abbrev levelIdeal : Ideal A :=
  Ideal.map m (RingHom.ker (Pi.evalAlgHom k (fun _ : G => k) z))

omit [SMulCommClass G k A] in
include hm hz in
/-- The group acts on the functions on the preimage of `z`. -/
theorem smul_mem_levelIdeal (g : G) {a : A} (ha : a ∈ levelIdeal m z) : g • a ∈ levelIdeal m z := by
  have h : levelIdeal m z ≤ (levelIdeal m z).comap (MulSemiringAction.toRingHom G A g) := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    change g • m f ∈ levelIdeal m z
    rw [← hm]
    refine Ideal.mem_map_of_mem m ?_
    change f (g⁻¹ * z * g) = 0
    rw [hz]
    exact hf
  exact h ha

/-- An element of the group acts on the functions on the preimage of `z`. -/
def levelAct (g : G) : (A ⧸ levelIdeal m z) →ₗ[k] A ⧸ levelIdeal m z :=
  Submodule.mapQ ((levelIdeal m z).restrictScalars k) ((levelIdeal m z).restrictScalars k)
    (DistribSMul.toLinearMap k A g) fun _ => smul_mem_levelIdeal hm hz g

/-- The action on the classes of functions is the action on the functions. -/
theorem levelAct_mk (g : G) (a : A) :
    levelAct hm hz g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (g • a) :=
  rfl

/-- The unit of the group acts as the identity. -/
theorem levelAct_one : levelAct hm hz 1 = LinearMap.id := LinearMap.ext fun x => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [levelAct_mk, one_smul, LinearMap.id_apply]

/-- A product in the group acts as the composite. -/
theorem levelAct_mul (g h : G) : levelAct hm hz (g * h) = levelAct hm hz g ∘ₗ levelAct hm hz h :=
  LinearMap.ext fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.comp_apply, levelAct_mk, levelAct_mk, levelAct_mk, mul_smul]

/-- The functions on the preimage of `z`, as a representation. -/
def levelRep : Action (ModuleCat.{0} k) G where
  V := ModuleCat.of k (A ⧸ levelIdeal m z)
  ρ :=
    { toFun := fun g => ModuleCat.ofHom (levelAct hm hz g)
      map_one' := congrArg ModuleCat.ofHom (levelAct_one hm hz)
      map_mul' := fun g h => congrArg ModuleCat.ofHom (levelAct_mul hm hz g h) }

/-- The class of a function on the preimage of `z`. -/
def levelMap : (algebraRep k G A).X ⟶ levelRep hm hz where
  hom := ModuleCat.ofHom (Ideal.Quotient.mkₐ k (levelIdeal m z)).toLinearMap
  comm _ := rfl

omit [Group G] [MulSemiringAction G A] [SMulCommClass G k A] in
/-- On the preimage of `z` multiplying by the comoment map of `f` is multiplying by the number
`f z`. -/
theorem mk_mul_moment (a : A) (f : G → k) :
    Ideal.Quotient.mk (levelIdeal m z) (a * m f) = Ideal.Quotient.mk _ (f z • a) := by
  rw [Ideal.Quotient.eq]
  have h : a * m f - f z • a = a * m (f - algebraMap k (G → k) (f z)) := by
    rw [map_sub, AlgHom.commutes, mul_sub, Algebra.smul_def, _root_.mul_comm a (algebraMap k A _)]
  rw [h]
  refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem m ?_)
  change f z - f z = 0
  exact sub_self _

variable [Finite G]

/-- The value at a central element is a quantum moment map. -/
theorem isQuantumMomentMap_valueHom : (groupCoend k G).IsQuantumMomentMap (valueHom hz).hom :=
  ⟨IsMonHom.one_hom (valueHom hz).hom, IsMonHom.mul_hom (valueHom hz).hom, fun _ _ =>
    Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun c : k =>
      TensorProduct.ext' fun _ _ => @_root_.mul_comm k _ c _)))⟩

/-- The relative tensor product maps to the functions on the preimage of `z`. -/
def toLevel : (Bimod.relTensor (momentHom m hm) (valueHom hz)).X ⟶ levelRep hm hz :=
  coequalizer.desc ((ρ_ _).hom ≫ levelMap hm hz) (Action.Hom.ext (ModuleCat.hom_ext
    (TensorProduct.ext_threefold fun (b : A) (f : G → k) (c : k) => by
      change Ideal.Quotient.mk (levelIdeal m z) (c • (b * m f)) =
        Ideal.Quotient.mk (levelIdeal m z) ((f z * c) • b)
      rw [mul_smul, smul_comm]
      exact congrArg (c • ·) (mk_mul_moment b f))))

/-- The class of a function in the relative tensor product. -/
def relMap : (algebraRep k G A).X ⟶ (Bimod.relTensor (momentHom m hm) (valueHom hz)).X :=
  (ρ_ (algebraRep k G A).X).inv ≫
    BraidedCategory.CoendAlgebra.relTensorCls (groupCoend k G) (momentHom m hm) (valueHom hz)

/-- The class of a function in the relative tensor product, as a linear map. -/
def relLinear : A →ₗ[k] (Bimod.relTensor (momentHom m hm) (valueHom hz)).X.V :=
  (relMap hm hz).hom.hom

/-- In the relative tensor product multiplying by the comoment map of `f` is multiplying by the
number `f z`. -/
theorem relLinear_mul_moment (a : A) (f : G → k) :
    relLinear hm hz (a * m f) = f z • relLinear hm hz a := by
  have h := congrArg (fun t => t.hom.hom ((a ⊗ₜ[k] f) ⊗ₜ[k] (1 : k)))
    (BraidedCategory.CoendAlgebra.relTensorCls_condition (groupCoend k G) (momentHom m hm)
      (valueHom hz))
  have h' : a ⊗ₜ[k] (f z * 1) = f z • (a ⊗ₜ[k] (1 : k)) := by
    rw [← smul_eq_mul, TensorProduct.tmul_smul]
  exact h.trans ((congrArg (BraidedCategory.CoendAlgebra.relTensorCls (groupCoend k G)
    (momentHom m hm) (valueHom hz)).hom.hom h').trans (LinearMap.map_smul _ _ _))

/-- The functions that vanish on the preimage of `z` are zero in the relative tensor product. -/
theorem relLinear_eq_zero {a : A} (ha : a ∈ levelIdeal m z) : relLinear hm hz a = 0 := by
  have h : ∀ b : A, relLinear hm hz (b * a) = 0 := by
    refine Submodule.span_induction (p := fun a _ => ∀ b : A, relLinear hm hz (b * a) = 0)
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨f, hf, rfl⟩ b
      refine (relLinear_mul_moment hm hz b f).trans ?_
      rw [show f z = 0 from hf, zero_smul]
    · exact fun b => by rw [mul_zero, map_zero]
    · exact fun x y _ _ hx hy b => by rw [mul_add, map_add, hx, hy, add_zero]
    · exact fun c x _ hx b => by rw [smul_eq_mul, ← _root_.mul_assoc, hx]
  rw [← _root_.one_mul a, h]

/-- The functions on the preimage of `z` map to the relative tensor product. -/
def ofLevelLinear : (A ⧸ levelIdeal m z) →ₗ[k]
    (Bimod.relTensor (momentHom m hm) (valueHom hz)).X.V :=
  ((levelIdeal m z).restrictScalars k).liftQ (relLinear hm hz)
    fun _ ha => relLinear_eq_zero hm hz ha

/-- The functions on the preimage of `z` map to the relative tensor product. -/
def ofLevel : levelRep hm hz ⟶ (Bimod.relTensor (momentHom m hm) (valueHom hz)).X where
  hom := ModuleCat.ofHom (ofLevelLinear hm hz)
  comm g := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun t => t.hom a) ((relMap hm hz).comm g))

/-- The map from the functions on the preimage of `z` to the relative tensor product respects the
classes of functions. -/
theorem levelMap_ofLevel : levelMap hm hz ≫ ofLevel hm hz = relMap hm hz :=
  rfl

/-- The map from the relative tensor product to the functions on the preimage of `z` respects the
classes of functions. -/
theorem relMap_toLevel : relMap hm hz ≫ toLevel hm hz = levelMap hm hz :=
  (Category.assoc _ _ _).trans ((congrArg ((ρ_ (algebraRep k G A).X).inv ≫ ·)
    (coequalizer.π_desc _ _)).trans (Iso.inv_hom_id_assoc _ _))

instance : Epi (relMap hm hz) :=
  ⟨fun _ _ w => coequalizer.hom_ext ((cancel_epi (ρ_ (algebraRep k G A).X).inv).1
    ((Category.assoc _ _ _).symm.trans (w.trans (Category.assoc _ _ _))))⟩

/-- The relative tensor product is the algebra of functions on the preimage of `z`. -/
def levelIso : levelRep hm hz ≅ (Bimod.relTensor (momentHom m hm) (valueHom hz)).X where
  hom := ofLevel hm hz
  inv := toLevel hm hz
  hom_inv_id := Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun t => t.hom.hom a) (relMap_toLevel hm hz)))
  inv_hom_id := by
    rw [← cancel_epi (relMap hm hz), reassoc_of% relMap_toLevel hm hz, levelMap_ofLevel,
      Category.comp_id]

/-- A function acts on the class of another one by their product. -/
theorem actLeft_relLinear (a b : A) :
    (Bimod.relTensor (momentHom m hm) (valueHom hz)).actLeft.hom.hom
      ((a : (algebraRep k G A).X.V) ⊗ₜ[k] relLinear hm hz b) = relLinear hm hz (a * b) :=
  congrArg (fun t => t.hom.hom (a ⊗ₜ[k] (b ⊗ₜ[k] (1 : k))))
    (BraidedCategory.CoendAlgebra.whiskerLeft_relTensorCls_actLeft (groupCoend k G)
      (momentHom m hm) (valueHom hz))

/-- An endomorphism of the bimodule is the multiplication by its value on the class of the
units. -/
theorem hom_relLinear {b : A} (e : Bimod.relTensor (momentHom m hm) (valueHom hz) ⟶
      Bimod.relTensor (momentHom m hm) (valueHom hz))
    (he : e.hom.hom.hom (relLinear hm hz 1) = relLinear hm hz b) (a : A) :
    e.hom.hom.hom (relLinear hm hz a) = relLinear hm hz (a * b) := by
  have h := congrArg (fun t => t.hom.hom ((a : (algebraRep k G A).X.V) ⊗ₜ[k] relLinear hm hz 1))
    e.left_act_hom
  rw [← actLeft_relLinear, ← he]
  refine Eq.trans ?_ h
  exact congrArg e.hom.hom.hom ((actLeft_relLinear hm hz a 1).trans
    (congrArg _ (_root_.mul_one a))).symm

end Quotient

section Reduction

variable [Fintype G] [DecidableEq G]

variable (k G) in
/-- A tensor with a function on the group is a function on the group with values in an algebra. -/
def values (B : Type) [CommRing B] [Algebra k B] : (G → k) ⊗[k] B ≃ₐ[k] (G → B) :=
  (Algebra.TensorProduct.comm k (G → k) B).trans (Algebra.TensorProduct.piScalarRight k k B G)

omit [Group G] in
/-- The tensor of `f` and `b` is the function with the values `f g • b`. -/
theorem values_tmul {B : Type} [CommRing B] [Algebra k B] (f : G → k) (b : B) (g : G) :
    values k G B (f ⊗ₜ[k] b) g = f g • b := by
  simp [values]

variable (k G A) in
/-- The action of the group on the scheme, on functions: `a` goes to the tensor with the values
`g⁻¹ a`. -/
def coaction : A →ₐ[k] (G → k) ⊗[k] A :=
  (values k G A).symm.toAlgHom.comp (AlgHom.pi fun g => MulSemiringAction.toAlgHom k A g⁻¹)

/-- The coaction of `a` has the value `g⁻¹ • a` at `g`. -/
theorem values_coaction (a : A) (g : G) : values k G A (coaction k G A a) g = g⁻¹ • a :=
  congrFun ((values k G A).apply_symm_apply _) g

omit [Group G] in
/-- A map of algebras in the second factor is applied to the values. -/
theorem values_map {B B' : Type} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    (f : B →ₐ[k] B') (t : (G → k) ⊗[k] B) (g : G) :
    values k G B' (Algebra.TensorProduct.map (AlgHom.id k (G → k)) f t) g =
      f (values k G B t g) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u b => simp [values_tmul]
  | add x y hx hy => simp [hx, hy]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

variable {m} {z : G} (hz : ∀ g : G, g⁻¹ * z * g = z)

/-- The functions on the classical reduction are the invariant functions on the preimage. -/
theorem mem_hamiltonianReductionRing_iff (x : A ⧸ levelIdeal m z) :
    x ∈ HopfAlgebra.hamiltonianReductionRing (coaction k G A) m (Pi.evalAlgHom k _ z) ↔
      ∀ g, levelAct hm hz g x = x := by
  have key : ∀ a : A, Algebra.TensorProduct.map (AlgHom.id k (G → k))
      (Ideal.Quotient.mkₐ k (levelIdeal m z)) (coaction k G A a) =
        1 ⊗ₜ[k] Ideal.Quotient.mk (levelIdeal m z) a ↔
      ∀ g, levelAct hm hz g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := fun a => by
    rw [← (values k G _).injective.eq_iff, funext_iff, (Equiv.inv G).forall_congr_left]
    refine forall_congr' fun g => ?_
    rw [values_map, values_coaction, values_tmul, levelAct_mk]
    simp
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact (key a).1 ha
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a, (key a).2 h, rfl⟩

/-- The functions on the classical reduction are the maps of the unit object to the functions on
the preimage. -/
def invariantEquiv :
    HopfAlgebra.hamiltonianReductionRing (coaction k G A) m (Pi.evalAlgHom k _ z) ≃ₗ[k]
      (𝟙_ (Action (ModuleCat.{0} k) G) ⟶ levelRep hm hz) where
  toFun x := ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k (A ⧸ levelIdeal m z) x.1), fun g =>
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      have h := (mem_hamiltonianReductionRing_iff hm hz x.1).1 x.2 g
      change (1 : k) • x.1 = levelAct hm hz g ((1 : k) • x.1)
      rw [one_smul, h]))⟩
  invFun f := ⟨f.hom.hom (1 : k), (mem_hamiltonianReductionRing_iff hm hz _).2 fun g =>
    (congrArg (fun t => t.hom (1 : k)) (f.comm g)).symm⟩
  map_add' x y := Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring (smul_add _ _ _)))
  map_smul' c x := Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring
    (smul_comm (1 : k) c x.1)))
  left_inv x := Subtype.ext (one_smul k x.1)
  right_inv f := Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _)))

/-- **The quantum Hamiltonian reduction of a classical moment map is the classical one.** -/
theorem isHamiltonianReduction_hamiltonianReductionRing :
    Bimod.IsHamiltonianReduction k
      (HopfAlgebra.hamiltonianReductionRing (coaction k G A) m (Pi.evalAlgHom k _ z))
      (momentHom m hm) (valueHom hz) := by
  have hφ := isQuantumMomentMap (momentHom m hm)
  have hψ := isQuantumMomentMap_valueHom (k := k) hz
  let e := (invariantEquiv hm hz).trans (Linear.homCongr k (Iso.refl _) (levelIso hm hz))
  have he : ∀ x, (e x).hom.hom (1 : k) = ofLevelLinear hm hz x.1 := fun x =>
    congrArg (ofLevelLinear hm hz) (one_smul k x.1)
  have key : ∀ a b h, Bimod.IsInvariantProduct (momentHom m hm) (valueHom hz) (e a) (e b) h →
      h = e (a * b) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ _ ⟨t, ht, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    refine Eq.trans ?_ (he _).symm
    refine (congrArg t.hom.hom.hom (he _)).trans (hom_relLinear hm hz t ?_ a)
    have h1 : relLinear hm hz 1 =
        (Bimod.relTensorOne (momentHom m hm) (valueHom hz)).hom.hom (1 : k) :=
      congrArg (relLinear hm hz) (map_one (algebraMap k A)).symm
    exact (congrArg t.hom.hom.hom h1).trans
      ((congrArg (fun u => u.hom.hom (1 : k)) ht).trans (he _))
  refine ⟨hφ, hψ, e, fun a b h => ⟨key a b h, ?_⟩⟩
  rintro rfl
  obtain ⟨h, hh, -⟩ := BraidedCategory.CoendAlgebra.existsUnique_isInvariantProduct
    (groupCoend k G) (momentHom m hm) (valueHom hz) hφ hψ (e a) (e b)
  exact key a b h hh ▸ hh

/-- The algebras which are the quantum Hamiltonian reduction of a classical moment map are the
algebras of functions on the classical Hamiltonian reduction. -/
theorem isHamiltonianReduction_iff {S : Type*} [Semiring S] [Algebra k S] :
    Bimod.IsHamiltonianReduction k S (momentHom m hm) (valueHom hz) ↔
      Nonempty (S ≃ₐ[k] HopfAlgebra.hamiltonianReductionRing (coaction k G A) m
        (Pi.evalAlgHom k _ z)) := by
  obtain ⟨hφ, hψ, e, he⟩ := isHamiltonianReduction_hamiltonianReductionRing hm hz
  refine ⟨?_, fun ⟨f⟩ => ⟨hφ, hψ, f.toLinearEquiv.trans e, fun a b h => ?_⟩⟩
  · rintro ⟨-, -, e', he'⟩
    let f := e'.trans e.symm
    have hf : ∀ a, e (f a) = e' a := fun a => e.apply_symm_apply _
    have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => e.injective (by
      rw [hf]
      exact (he (f a) (f b) _).1 (by rw [hf, hf]; exact (he' a b _).2 rfl))
    obtain ⟨x, hx⟩ := f.surjective 1
    refine ⟨AlgEquiv.ofLinearEquiv f ?_ hmul⟩
    have h := hmul 1 x
    rwa [_root_.one_mul, hx, _root_.mul_one, eq_comm] at h
  · exact (he (f a) (f b) h).trans (by rw [← map_mul]; rfl)

/-- The classical Hamiltonian reduction is the spectrum of the quantum one. -/
theorem nonempty_hamiltonianReduction_iso {S : Type} [CommRing S] [Algebra k S]
    (h : Bimod.IsHamiltonianReduction k S (momentHom m hm) (valueHom hz)) :
    Nonempty (HopfAlgebra.hamiltonianReduction (coaction k G A) m (Pi.evalAlgHom k _ z) ≅
      AlgebraicGeometry.Spec (CommRingCat.of S)) := by
  obtain ⟨f⟩ := (isHamiltonianReduction_iff hm hz).1 h
  exact ⟨AlgebraicGeometry.Scheme.Spec.mapIso f.toRingEquiv.toCommRingCatIso.op⟩

end Reduction

end SharedLemmasB.HamiltonianReduction

end
