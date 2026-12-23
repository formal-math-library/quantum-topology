/-
The homology of the induced bar complex is the homology of the kernel.
-/
import Canon.Lemmas.StableMappingClass.GroupHomology.BarAugmentation
import Canon.Lemmas.StableMappingClass.GroupHomology.CycleLift
import Canon.Lemmas.StableMappingClass.GroupHomology.InducedBar
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro

/-!
# The induced bar complex computes the homology of the kernel

For a homomorphism `p : E →* G` onto `G` with kernel `S`, the bar complex of `E`, restricted to
`S`, is a projective resolution, so its coinvariants under `S` compute the homology of `S`.  These
coinvariants are the underlying modules of `inducedBar k p`, and the inclusion of tuples induces
isomorphisms in homology (`StableMappingClass.isIso_homologyMap_kernelToInducedBar`).
-/

universe u

open CategoryTheory Finsupp Rep TensorProduct

noncomputable section

namespace StableMappingClass

variable (k : Type u) [CommRing k] {E G : Type u} [Group E] [Group G] (p : E →* G)

/-- The inclusion of the tuples of a subgroup, in each degree of the bar complexes. -/
def barRestrictF (S : Subgroup E) (n : ℕ) :
    Rep.free k S (Fin n → S) ⟶ Rep.res S.subtype (Rep.free k E (Fin n → E)) :=
  Rep.ofHom ⟨Finsupp.lsum k fun x => (Finsupp.lsingle fun i => (x i : E)) ∘ₗ
    MonoidAlgebra.mapDomainLinearMap k k S.subtype, fun s => by
    refine Finsupp.lhom_ext' fun x => MonoidAlgebra.lhom_ext' fun t => LinearMap.ext_ring ?_
    simp⟩

/-- The value of the inclusion on a generator times an element of the subgroup. -/
theorem barRestrictF_single (S : Subgroup E) (n : ℕ) (x : Fin n → S) (s : S) (r : k) :
    (barRestrictF k S n).hom (single x (.single s r)) =
      single (fun i => (x i : E)) (.single (s : E) r) := by
  simp [barRestrictF, ← Representation.IntertwiningMap.toLinearMap_apply]

/-- The contraction of a tuple in a subgroup. -/
theorem coe_contractNth (S : Subgroup E) (n : ℕ) (j : Fin (n + 1)) (x : Fin (n + 1) → S) :
    (fun i => (j.contractNth (α := S) (· * ·) x i : E)) =
      j.contractNth (α := E) (· * ·) (fun i => (x i : E)) := by
  funext i
  simp only [Fin.contractNth]
  split_ifs <;> rfl

/-- The inclusions commute with the differentials. -/
theorem barRestrictF_comm (S : Subgroup E) (n : ℕ) :
    barRestrictF k S (n + 1) ≫ Rep.resMap S.subtype (barComplex.d k E n) =
      barComplex.d k S n ≫ barRestrictF k S n := by
  refine free_ext k S _ _ _ fun x => ?_
  refine (congrArg (barComplex.d k E n).hom (barRestrictF_single k S _ x 1 1)).trans ?_
  refine Eq.trans ?_ (congrArg (barRestrictF k S n).hom (barComplex.d_single n x)).symm
  refine (barComplex.d_single n fun i => (x i : E)).trans ?_
  rw [map_add, map_sum, barRestrictF_single]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [barRestrictF_single, coe_contractNth]
  rfl

/-- The bar complex of a subgroup mapped into the restricted bar complex of the group. -/
def barRestrict (S : Subgroup E) :
    barComplex k S ⟶ ((resFunctor S.subtype).mapProjectiveResolution
      (barResolution k E)).complex :=
  ChainComplex.ofHom (barRestrictF k S) fun n => by
    rw [barComplex.d_def]
    change _ ≫ Rep.resMap S.subtype ((barComplex k E).d (n + 1) n) = _
    rw [barComplex.d_def]
    exact barRestrictF_comm k S n

/-- The inclusion respects the augmentations. -/
theorem barRestrict_π (S : Subgroup E) :
    barRestrict k S ≫ ((resFunctor S.subtype).mapProjectiveResolution (barResolution k E)).π =
      (barResolution k S).π := by
  refine HomologicalComplex.to_single_hom_ext (free_ext k S _ _ _ fun x => ?_)
  refine Eq.trans ?_ (barResolution_π_f_zero_single k S x 1 1).symm
  refine Eq.trans ?_ (barResolution_π_f_zero_single k E (fun i => (x i : E)) 1 1)
  exact congrArg ((barResolution k E).π.f 0).hom (barRestrictF_single k S 0 x 1 1)

/-- The coinvariants of the restricted free representation, as the free representation of the
quotient: push the group elements forward. -/
def coinvariantsToInduced (α : Type u) :
    ((Rep.coinvariantsTensor k p.ker).obj (Rep.trivial k p.ker k)).obj
      (Rep.res p.ker.subtype (Rep.free k E α)) →ₗ[k] (α →₀ MonoidAlgebra k G) :=
  Representation.Coinvariants.lift _
    (TensorProduct.lift ((LinearMap.lsmul k (α →₀ MonoidAlgebra k G)).compl₂
      (Finsupp.mapRange.linearMap (MonoidAlgebra.mapDomainLinearMap k k p)))) fun s => by
    refine TensorProduct.ext' fun a v => ?_
    change (a : k) • (Finsupp.mapRange.linearMap (MonoidAlgebra.mapDomainLinearMap k k p)
      ((Rep.free k E α).ρ (s : E) v) : α →₀ MonoidAlgebra k G) = (a : k) •
        (Finsupp.mapRange.linearMap (MonoidAlgebra.mapDomainLinearMap k k p) v :)
    congr 1
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single x b =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [single_add, map_add, hu, hv]
      | single e r => simp [show p (s : E) = 1 from s.2]

/-- The value of the map on a generator. -/
theorem coinvariantsToInduced_mk (α : Type u) (a : k) (x : α) (e : E) (r : k) :
    coinvariantsToInduced k p α
      (Representation.Coinvariants.mk _ (a ⊗ₜ single x (.single e r))) =
      a • single x (.single (p e) r) := by
  change a • (Finsupp.mapRange.linearMap (MonoidAlgebra.mapDomainLinearMap k k p)
    (single x (MonoidAlgebra.single e r))) = _
  simp

variable (hp : Function.Surjective p)
include hp

/-- The map from the coinvariants is bijective: a section of `p` gives the inverse. -/
theorem bijective_coinvariantsToInduced (α : Type u) :
    Function.Bijective (coinvariantsToInduced k p α) := by
  let sec := Function.surjInv hp
  let φ : (α →₀ MonoidAlgebra k G) →ₗ[k]
      ((Rep.coinvariantsTensor k p.ker).obj (Rep.trivial k p.ker k)).obj
        (Rep.res p.ker.subtype (Rep.free k E α)) :=
    (Representation.Coinvariants.mk _ ∘ₗ TensorProduct.mk k k _ 1) ∘ₗ
      Finsupp.mapRange.linearMap (MonoidAlgebra.mapDomainLinearMap k k sec)
  have hφ : ∀ x γ (r : k), φ (single x (.single γ r)) =
      Representation.Coinvariants.mk _ ((1 : k) ⊗ₜ single x (.single (sec γ) r)) := fun x γ r => by
    simp [φ]
  refine Function.bijective_iff_has_inverse.2 ⟨φ, LinearMap.congr_fun
    (show φ ∘ₗ coinvariantsToInduced k p α = LinearMap.id from ?_), LinearMap.congr_fun
    (show coinvariantsToInduced k p α ∘ₗ φ = LinearMap.id from ?_)⟩
  · refine Representation.Coinvariants.hom_ext <| TensorProduct.ext <| LinearMap.ext_ring <|
      Finsupp.lhom_ext' fun x => MonoidAlgebra.lhom_ext' fun e => LinearMap.ext_ring ?_
    change φ (coinvariantsToInduced k p α
      (Representation.Coinvariants.mk _ ((1 : k) ⊗ₜ single x (.single e 1)))) = _
    rw [coinvariantsToInduced_mk, one_smul, hφ]
    have hs : sec (p e) * e⁻¹ ∈ p.ker := by
      simp [MonoidHom.mem_ker, sec, Function.surjInv_eq hp]
    refine (Representation.Coinvariants.mk_eq_iff _).2 ?_
    refine Representation.Coinvariants.mem_ker_of_eq (⟨_, hs⟩ : p.ker)
      ((1 : k) ⊗ₜ single x (.single e 1)) _ ?_
    change _ ⊗ₜ ((Rep.free k E α).ρ (sec (p e) * e⁻¹) (single x (.single e 1))) -
      (1 : k) ⊗ₜ single x (.single e 1) = _
    simp
  · refine Finsupp.lhom_ext' fun x => MonoidAlgebra.lhom_ext' fun γ => LinearMap.ext_ring ?_
    change coinvariantsToInduced k p α (φ (single x (.single γ 1))) = _
    rw [hφ, coinvariantsToInduced_mk]
    simp [sec, Function.surjInv_eq hp]

omit hp in
/-- The underlying complex of modules of the induced bar complex. -/
abbrev inducedBarModules : ChainComplex (ModuleCat.{u} k) ℕ :=
  ((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex _).obj (inducedBar k p)

omit hp in
/-- The map from the chains of the kernel to the induced complex, in degree `n`. -/
def kernelToInducedBarF (n : ℕ) :
    ((Fin n → p.ker) →₀ k) →ₗ[k] ((Fin n → E) →₀ MonoidAlgebra k G) :=
  Finsupp.lsum k fun x => (Finsupp.lsingle fun i => (x i : E)) ∘ₗ MonoidAlgebra.lsingle 1

omit hp in
/-- The value of the map from the chains of the kernel. -/
theorem kernelToInducedBarF_single (n : ℕ) (x : Fin n → p.ker) (r : k) :
    kernelToInducedBarF k p n (single x r) = single (fun i => (x i : E)) (.single 1 r) := by
  simp [kernelToInducedBarF]

omit hp in
/-- The map from the chains of the kernel commutes with the differentials. -/
theorem kernelToInducedBarF_comm (n : ℕ) (v : (Fin (n + 1) → p.ker) →₀ k) :
    (inducedBarD k p n).hom (kernelToInducedBarF k p (n + 1) v) =
      kernelToInducedBarF k p n
        (groupHomology.inhomogeneousChains.d (Rep.trivial k p.ker k) n v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    rw [kernelToInducedBarF_single, inducedBarD_single]
    refine Eq.trans ?_ (congrArg (kernelToInducedBarF k p n)
      (groupHomology.inhomogeneousChains.d_single (A := Rep.trivial k p.ker k) n x r)).symm
    rw [map_add, map_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
    · rw [show p (x 0 : E) = 1 from (x 0).2, one_mul]
      exact (kernelToInducedBarF_single k p n _ r).symm
    · rw [map_smul]
      refine Eq.trans ?_ (congrArg _ (kernelToInducedBarF_single k p n _ r)).symm
      rw [coe_contractNth, smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_comm]

omit hp in
/-- **The chain map from the chains of the kernel to the induced bar complex.** -/
def kernelToInducedBar :
    groupHomology.inhomogeneousChains (Rep.trivial k p.ker k) ⟶ inducedBarModules k p :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (kernelToInducedBarF k p n)) fun n => by
    rw [groupHomology.inhomogeneousChains.d_def]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    refine Eq.trans ?_ (kernelToInducedBarF_comm k p n v)
    change ((inducedBar k p).d (n + 1) n).hom _ = _
    rw [inducedBar_d]
    rfl

/-- The coinvariants of the restricted bar resolution are the induced bar complex. -/
def inducedBarModulesIso :
    (((resFunctor p.ker.subtype).mapProjectiveResolution
      (barResolution k E)).complex.coinvariantsTensorObj (Rep.trivial k p.ker k)) ≅
      inducedBarModules k p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.ofBijective _
      (bijective_coinvariantsToInduced k p hp (Fin n → E))).toModuleIso)
    fun i j hij => by
      obtain rfl : j + 1 = i := hij
      refine ModuleCat.hom_ext (Representation.Coinvariants.hom_ext ?_)
      refine TensorProduct.ext' fun a v => ?_
      change ((inducedBar k p).d (j + 1) j).hom (a • inducedBarPush k p _ v) =
        a • inducedBarPush k p j (((barComplex k E).d (j + 1) j).hom v)
      rw [inducedBar_d, barComplex.d_def]
      exact (map_smul (inducedBarD k p j).hom.toLinearMap a _).trans
        (congrArg (a • ·) (inducedBarPush_d k p j v).symm)

open Classical in
/-- **The chains of the kernel and the induced bar complex have the same homology.** -/
theorem isIso_homologyMap_kernelToInducedBar (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (kernelToInducedBar k p) n) := by
  let S := p.ker
  let P := barResolution k S
  let Q := (resFunctor S.subtype).mapProjectiveResolution (barResolution k E)
  let F := (Rep.coinvariantsTensor k S).obj (Rep.trivial k S k)
  let e := ProjectiveResolution.homotopyEquiv P Q
  let j : P.complex ⟶ Q.complex := barRestrict k S
  have hj : Homotopy j e.hom := ProjectiveResolution.liftHomotopy (𝟙 _) j e.hom
    ((barRestrict_π k S).trans (by rw [CategoryTheory.Functor.map_id, Category.comp_id]))
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id]
        exact ProjectiveResolution.homotopyEquiv_hom_π P Q)
  have h1 : IsIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map j) n) := by
    rw [(F.mapHomotopy hj).homologyMap_eq n]
    exact ((F.mapHomotopyEquiv e).toHomologyIso n).isIso_hom
  have heq : kernelToInducedBar k p =
      (groupHomology.inhomogeneousChainsIso (Rep.trivial k S k)).hom ≫
        (F.mapHomologicalComplex _).map j ≫ (inducedBarModulesIso k p hp).hom := by
    refine HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext ?_
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    change kernelToInducedBarF k p m (single x 1) = coinvariantsToInduced k p (Fin m → E) _
    rw [kernelToInducedBarF_single]
    symm
    refine (congrArg (fun z => coinvariantsToInduced k p (Fin m → E) ((F.map (j.f m)).hom z))
      (Rep.finsuppToCoinvariantsTensorFree_single (A := Rep.trivial k S k) x (1 : k))).trans ?_
    change coinvariantsToInduced k p (Fin m → E) (Representation.Coinvariants.mk _
      ((1 : k) ⊗ₜ (barRestrictF k S m).hom (single x (.single 1 1)))) = _
    rw [barRestrictF_single, coinvariantsToInduced_mk, one_smul, Subgroup.coe_one, map_one]
  rw [heq, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h1 inferInstance)

end StableMappingClass
