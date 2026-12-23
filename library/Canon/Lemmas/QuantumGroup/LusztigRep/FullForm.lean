/-
The locally finite objects of `Rep_q(G)` as modules over Lusztig's quantum group.
-/
import Canon.Lemmas.QuantumGroup.FullForm.RootBinomial
import Canon.Lemmas.QuantumGroup.LusztigRep.FiniteSubobject
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.QuantumGroup.LusztigRepLocallyFinite
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# `Rep_q(G)` as a category of modules

An object of `Rep_q(G)` is a module over the restricted quantum group with a grading by the weight
lattice `Λ` as part of the data.  Lusztig's quantum group `U_q^L` also contains the binomial
elements of the whole torus, and over it the weights are determined by the action, at every `q`.

* `QuantumGroup.LocallyFiniteLusztigRep.exists_equivalence`: the category of the locally finite
  objects is equivalent to the category of the locally finite-dimensional modules over `U_q^L` whose
  weights lie in `Λ`; its morphisms are all module maps.
-/

open CategoryTheory
open scoped ModuleCat

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- The locally finite-dimensional modules over Lusztig's quantum group `U_q^L` of `G` that are
spanned by vectors whose weights lie in the weight lattice of `G`. -/
def LusztigUq.isLocallyFinite (G : ReductiveDatum I Λ) (q : ℂˣ) :
    ObjectProperty (ModuleCat.{0} (LusztigUq G.latticeDatum q)) := fun M =>
  (∀ m : M, ∃ N : Submodule (LusztigUq G.latticeDatum q) M, m ∈ N ∧ Module.Finite ℂ N) ∧
    ⨆ x, weightSpace G q (Algebra.lsmul ℂ ℂ M) x = ⊤

variable {G : ReductiveDatum I Λ} {q : ℂˣ}

namespace LusztigRep

/-- Lusztig's quantum group acts on the objects of `Rep_q(G)`, with the pieces of the grading as
weight spaces. -/
theorem exists_fullAction (X : LusztigRep G ℂ q) :
    ∃ Φ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ X.V,
      (∀ u, Φ (LusztigUq.ofRestricted G.latticeDatum q u) = X.ρ u) ∧
        ∀ x, LusztigUq.weightSpace G q Φ x = X.weight x := by
  obtain ⟨Φ, h1, h2⟩ := LusztigUq.exists_extension X.ρ X.iSupIndep_weight X.iSup_weight X.K_apply
    X.kBinomial_apply X.E_mem X.F_mem
  have hle (x) : X.weight x ≤ LusztigUq.weightSpace G q Φ x := fun v hv =>
    LusztigUq.mem_weightSpace.2 fun μ => ⟨by
      rw [← LusztigUq.ofRestricted_K, h1]
      exact X.K_apply μ x v hv, fun n => h2 μ n x v hv⟩
  refine ⟨Φ, h1, fun x => le_antisymm (fun v hv => ?_) (hle x)⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    ((X.isCompl_weight x).sup_eq_top.symm ▸ Submodule.mem_top : v ∈ _)
  have h0 : b = 0 := Submodule.disjoint_def.1 (LusztigUq.iSupIndep_weightSpace Φ x) b
    ((Submodule.add_mem_iff_right _ (hle x ha)).1 hv) (iSup₂_mono (fun y _ => hle y) hb)
  rwa [h0, add_zero]

/-- The action of Lusztig's quantum group on an object of `Rep_q(G)`. -/
def fullAction (X : LusztigRep G ℂ q) : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ X.V :=
  X.exists_fullAction.choose

theorem fullAction_ofRestricted (X : LusztigRep G ℂ q) (u : RestrictedUq G.latticeDatum ℂ q) :
    X.fullAction (LusztigUq.ofRestricted G.latticeDatum q u) = X.ρ u :=
  X.exists_fullAction.choose_spec.1 u

theorem weightSpace_fullAction (X : LusztigRep G ℂ q) (x : Λ) :
    LusztigUq.weightSpace G q X.fullAction x = X.weight x :=
  X.exists_fullAction.choose_spec.2 x

/-- Maps that commute with the action of Lusztig's quantum group keep the weights. -/
theorem _root_.QuantumGroup.LusztigUq.map_mem_weightSpace {V W : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {Φ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ V}
    {Ψ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ W} {f : V →ₗ[ℂ] W}
    (h : ∀ u v, f (Φ u v) = Ψ u (f v)) {x : Λ} {v : V} (hv : v ∈ LusztigUq.weightSpace G q Φ x) :
    f v ∈ LusztigUq.weightSpace G q Ψ x :=
  LusztigUq.mem_weightSpace.2 fun μ => ⟨by
    rw [← h, (LusztigUq.mem_weightSpace.1 hv μ).1, map_smul], fun n => by
    rw [← h, (LusztigUq.mem_weightSpace.1 hv μ).2 n, map_smul]⟩

/-- The maps that commute with an action of the restricted quantum group and keep the weights
commute with the action of Lusztig's quantum group. -/
theorem comp_eq_of_mem_weightSpace {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {Φ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ V}
    {Ψ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ W} {f : V →ₗ[ℂ] W}
    (h : ∀ u, f ∘ₗ Φ (LusztigUq.ofRestricted G.latticeDatum q u) =
      Ψ (LusztigUq.ofRestricted G.latticeDatum q u) ∘ₗ f)
    (hV : ⨆ x, LusztigUq.weightSpace G q Φ x = ⊤)
    (hf : ∀ x, ∀ v ∈ LusztigUq.weightSpace G q Φ x, f v ∈ LusztigUq.weightSpace G q Ψ x)
    (u : LusztigUq G.latticeDatum q) : f ∘ₗ Φ u = Ψ u ∘ₗ f := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (LusztigUq.ofRestricted G.latticeDatum q) ∪
      {x | ∃ μ n, x = LusztigUq.binom G.latticeDatum q μ n}) := by
    rw [LusztigUq.adjoin_range_ofRestricted_union]
    exact Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨u, rfl⟩ | ⟨μ, n, rfl⟩ := hu
    · exact h u
    · refine LinearMap.ext_of_iSup_eq_top hV fun x v hv => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, (LusztigUq.mem_weightSpace.1 hv μ).2 n,
        (LusztigUq.mem_weightSpace.1 (hf x v hv) μ).2 n, map_smul]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    ext v
    simp
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]

variable (G q) in
/-- The functor from `Rep_q(G)` to the modules over Lusztig's quantum group. -/
def toModuleCat : LusztigRep G ℂ q ⥤ ModuleCat.{0} (LusztigUq G.latticeDatum q) where
  obj X := letI := Module.compHom X.V X.fullAction.toRingHom; ModuleCat.of _ X.V
  map {X Y} g := letI := Module.compHom X.V X.fullAction.toRingHom
    letI := Module.compHom Y.V Y.fullAction.toRingHom
    ModuleCat.ofHom
      { g.1 with
        map_smul' := fun u v => LinearMap.congr_fun (comp_eq_of_mem_weightSpace (f := g.1)
          (fun u => by rw [fullAction_ofRestricted, fullAction_ofRestricted, g.2.1])
          (by simp only [weightSpace_fullAction, X.iSup_weight])
          (fun x v hv => by
            rw [weightSpace_fullAction] at hv ⊢
            exact g.2.2 x v hv) u) v }

/-- The underlying vector space of an object, as that of its module. -/
def moduleEquiv (X : LusztigRep G ℂ q) : X.V ≃ₗ[ℂ] (toModuleCat G q).obj X where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := (LinearMap.congr_fun (X.fullAction.commutes c) v).symm

theorem mem_weight_iff (X : LusztigRep G ℂ q) (x : Λ) (v : X.V) :
    v ∈ X.weight x ↔ X.moduleEquiv v ∈ LusztigUq.weightSpace G q
      (Algebra.lsmul ℂ ℂ ((toModuleCat G q).obj X)) x := by
  rw [← X.weightSpace_fullAction]
  exact ⟨LusztigUq.map_mem_weightSpace (f := X.moduleEquiv.toLinearMap) fun _ _ => rfl,
    LusztigUq.map_mem_weightSpace (f := X.moduleEquiv.symm.toLinearMap) fun _ _ => rfl⟩

theorem isLocallyFinite_toModuleCat {X : LusztigRep G ℂ q} (hX : isLocallyFiniteDim G ℂ q X) :
    LusztigUq.isLocallyFinite G q ((toModuleCat G q).obj X) := by
  refine ⟨fun m => ?_, top_le_iff.1 ?_⟩
  · obtain ⟨N, hm, hN, hρ, hw⟩ := hX (X.moduleEquiv.symm m)
    have hΦ (u) : ∀ v ∈ N, X.fullAction u v ∈ N := by
      have hu : u ∈ Algebra.adjoin ℂ (Set.range (LusztigUq.ofRestricted G.latticeDatum q) ∪
          {x | ∃ μ n, x = LusztigUq.binom G.latticeDatum q μ n}) := by
        rw [LusztigUq.adjoin_range_ofRestricted_union]
        exact Algebra.mem_top
      induction hu using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨u, rfl⟩ | ⟨μ, n, rfl⟩ := hu
        · intro v hv
          rw [fullAction_ofRestricted]
          exact hρ u v hv
        · refine fun v hv => (iSup_le fun x v hv => ?_ :
            ⨆ x, N ⊓ X.weight x ≤ N.comap (X.fullAction _)) (hw hv)
          rw [← weightSpace_fullAction] at hv
          rw [Submodule.mem_comap, (LusztigUq.mem_weightSpace.1 hv.2 μ).2 n]
          exact N.smul_mem _ hv.1
      | algebraMap r =>
        intro v hv
        rw [AlgHom.commutes]
        exact N.smul_mem r hv
      | add a b _ _ ha hb =>
        intro v hv
        rw [map_add]
        exact N.add_mem (ha v hv) (hb v hv)
      | mul a b _ _ ha hb =>
        intro v hv
        rw [map_mul]
        exact ha _ (hb v hv)
    let N' : Submodule (LusztigUq G.latticeDatum q) ((toModuleCat G q).obj X) :=
      { carrier := {v | X.moduleEquiv.symm v ∈ N}
        zero_mem' := N.zero_mem
        add_mem' := N.add_mem
        smul_mem' := fun u v hv => hΦ u v hv }
    exact ⟨N', hm, Module.Finite.of_surjective
      ((X.moduleEquiv.toLinearMap ∘ₗ N.subtype).codRestrict (N'.restrictScalars ℂ) fun v => v.2)
      fun v => ⟨⟨X.moduleEquiv.symm v.1, v.2⟩, rfl⟩⟩
  · rw [← X.moduleEquiv.range, LinearMap.range_eq_map, ← X.iSup_weight, Submodule.map_iSup]
    exact iSup_mono fun x => Submodule.map_le_iff_le_comap.2 fun v hv => (X.mem_weight_iff x v).1 hv

instance : (toModuleCat G q).Faithful where
  map_injective h := Subtype.ext (LinearMap.ext fun v => congrArg (fun g => g.hom v) h)

instance : (toModuleCat G q).Full where
  map_surjective {X Y} g := by
    let f : X.V →ₗ[ℂ] Y.V := Y.moduleEquiv.symm.toLinearMap ∘ₗ
      (g.hom.restrictScalars ℂ) ∘ₗ X.moduleEquiv.toLinearMap
    have hf : ∀ u v, f (X.fullAction u v) = Y.fullAction u (f v) := fun u v => g.hom.map_smul u v
    refine ⟨⟨f, fun u => ?_, fun x v hv => ?_⟩, rfl⟩
    · rw [← fullAction_ofRestricted, ← fullAction_ofRestricted]
      exact LinearMap.ext (hf _)
    · rw [← weightSpace_fullAction] at hv ⊢
      exact LusztigUq.map_mem_weightSpace hf hv

/-- In a locally finite-dimensional module only finitely many terms of a sequence of vectors
`u r • m` of different weights do not vanish. -/
theorem _root_.QuantumGroup.LusztigUq.finite_ne_zero
    {M : ModuleCat.{0} (LusztigUq G.latticeDatum q)} (hM : LusztigUq.isLocallyFinite G q M)
    {u : ℕ → LusztigUq G.latticeDatum q} {α : Λ} (hα : α ≠ 0)
    (h : ∀ x, ∀ m ∈ LusztigUq.weightSpace G q (Algebra.lsmul ℂ ℂ M) x, ∀ r : ℕ,
      u r • m ∈ LusztigUq.weightSpace G q (Algebra.lsmul ℂ ℂ M) (x + r • α)) (m : M) :
    {r : ℕ | u r • m ≠ 0}.Finite := by
  have hm : m ∈ ⨆ x, LusztigUq.weightSpace G q (Algebra.lsmul ℂ ℂ M) x := hM.2 ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem x m hm =>
    obtain ⟨N, hmN, hN⟩ := hM.1 m
    have hd : Function.Injective fun r : ℕ => x + r • α := fun a b hab =>
      Nat.cast_injective (R := ℤ) (smul_left_injective ℤ hα (by simpa using add_left_cancel hab))
    have hli : LinearIndependent ℂ fun r : {r : ℕ | u r • m ≠ 0} => u r • m :=
      ((LusztigUq.iSupIndep_weightSpace (Algebra.lsmul ℂ ℂ M)).comp
        (hd.comp Subtype.val_injective)).linearIndependent _ (fun r => h x m hm r) fun r => r.2
    have hli' : LinearIndependent ℂ fun r : {r : ℕ | u r • m ≠ 0} =>
        (⟨u r • m, N.smul_mem _ hmN⟩ : N.restrictScalars ℂ) :=
      LinearIndependent.of_comp (Submodule.subtype _) hli
    have : Module.Finite ℂ (N.restrictScalars ℂ) := hN
    exact Set.finite_coe_iff.1 hli'.finite
  | zero => simp
  | add a b _ _ ha hb =>
    refine (ha.union hb).subset fun r hr => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hr (by rw [smul_add, h.1, h.2, add_zero])

theorem root_ne_zero (G : ReductiveDatum I Λ) (i : I) : G.root i ≠ 0 := fun h => by
  have := G.coroot_root i i
  rw [h, map_zero, G.cartan.cartan_diag] at this
  norm_num at this

/-- Every locally finite-dimensional module over Lusztig's quantum group whose weights lie in the
weight lattice comes from an object of `Rep_q(G)`. -/
theorem exists_iso {M : ModuleCat.{0} (LusztigUq G.latticeDatum q)}
    (hM : LusztigUq.isLocallyFinite G q M) :
    ∃ X : LusztigRep G ℂ q, Nonempty ((toModuleCat G q).obj X ≅ M) := by
  let Φ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ M := Algebra.lsmul ℂ ℂ M
  let ι : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] LusztigUq G.latticeDatum q :=
    LusztigUq.ofRestricted G.latticeDatum q
  let X : LusztigRep G ℂ q :=
    { V := M
      ρ := Φ.comp ι
      weight := LusztigUq.weightSpace G q Φ
      iSupIndep_weight := LusztigUq.iSupIndep_weightSpace Φ
      iSup_weight := hM.2
      K_apply := fun μ x v hv => by
        refine Eq.trans ?_ (LusztigUq.mem_weightSpace.1 hv μ).1
        exact congrArg (fun u => Φ u v) (LusztigUq.ofRestricted_K G.latticeDatum q μ)
      kBinomial_apply := fun i c t x v hv => LusztigUq.ofRestricted_kBinomial_apply hv i c t
      E_mem := fun i r x v hv => by
        have h := LusztigUq.E_apply_mem_weightSpace hv i r
        rwa [← LusztigUq.ofRestricted_E] at h
      F_mem := fun i r x v hv => by
        have h := LusztigUq.F_apply_mem_weightSpace hv i r
        rwa [← LusztigUq.ofRestricted_F] at h
      finite_E := fun i v => LusztigUq.finite_ne_zero hM (root_ne_zero G i) (fun x m hm r => by
        have h := LusztigUq.E_apply_mem_weightSpace hm i r
        rwa [← LusztigUq.ofRestricted_E] at h) v
      finite_F := fun i v => LusztigUq.finite_ne_zero hM (neg_ne_zero.2 (root_ne_zero G i))
        (fun x m hm r => by
          have h := LusztigUq.F_apply_mem_weightSpace hm i r
          rwa [← LusztigUq.ofRestricted_F, sub_eq_add_neg, ← smul_neg] at h) v }
  have h : ∀ u, X.fullAction u = Φ u := fun u =>
    (comp_eq_of_mem_weightSpace (Φ := Φ) (Ψ := X.fullAction) (f := LinearMap.id)
      (fun u => by
        rw [fullAction_ofRestricted]
        rfl) hM.2 (fun x v hv => by
          rw [weightSpace_fullAction]
          exact hv) u).symm
  let e : (toModuleCat G q).obj X ≃ₗ[LusztigUq G.latticeDatum q] M :=
    { toFun := X.moduleEquiv.symm
      invFun := X.moduleEquiv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun u v => LinearMap.congr_fun (h u) v }
  exact ⟨X, ⟨e.toModuleIso⟩⟩

end LusztigRep

/-- **The locally finite objects of `Rep_q(G)` are the locally finite-dimensional modules over
Lusztig's quantum group whose weights lie in the weight lattice of `G`**, with all module maps as
morphisms; the grading is that by the weight spaces. -/
theorem LocallyFiniteLusztigRep.exists_equivalence (G : ReductiveDatum I Λ) (q : ℂˣ) :
    ∃ (e : LocallyFiniteLusztigRep G ℂ q ≌ (LusztigUq.isLocallyFinite G q).FullSubcategory)
      (f : ∀ X : LocallyFiniteLusztigRep G ℂ q, X.obj.V ≃ₗ[ℂ] (e.functor.obj X).obj),
      (∀ X Y (g : X ⟶ Y) v, (e.functor.map g).hom (f X v) = f Y (g.hom.1 v)) ∧
      (∀ X u v, f X (X.obj.ρ u v) = LusztigUq.ofRestricted G.latticeDatum q u • f X v) ∧
      ∀ X x v, v ∈ X.obj.weight x ↔
        f X v ∈ LusztigUq.weightSpace G q (Algebra.lsmul ℂ ℂ (e.functor.obj X).obj) x := by
  let F : LocallyFiniteLusztigRep G ℂ q ⥤ (LusztigUq.isLocallyFinite G q).FullSubcategory :=
    (LusztigUq.isLocallyFinite G q).lift (ObjectProperty.ι _ ⋙ LusztigRep.toModuleCat G q)
      fun X => LusztigRep.isLocallyFinite_toModuleCat X.property
  have : F.EssSurj := ⟨fun M => by
    obtain ⟨X, ⟨i⟩⟩ := LusztigRep.exists_iso M.property
    exact ⟨⟨X, X.exists_finite_subobject⟩, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso i⟩⟩⟩
  have : F.IsEquivalence := { }
  refine ⟨F.asEquivalence, fun X => X.obj.moduleEquiv, fun X Y g v => rfl, fun X u v => ?_,
    fun X x v => X.obj.mem_weight_iff x v⟩
  rw [← LusztigRep.fullAction_ofRestricted]
  rfl

end QuantumGroup

end
