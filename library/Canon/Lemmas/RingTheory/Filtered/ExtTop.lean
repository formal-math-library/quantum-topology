import Canon.Lemmas.RingTheory.Filtered.ExtVanishing

/-!
# Extensions by the ring as modules over the opposite ring

Right multiplications make the extensions of a module by the ring a module over the opposite
ring. Along the resolution by stages the maps out of the stage `n` give all extensions of degree
`n` of the presented module, and those which factor through the free module before give zero.

## Main results

* `FilteredAlgebra.DualExt`: the module over the opposite ring, contravariant by
  `FilteredAlgebra.dualExtMap`.
* `FilteredAlgebra.SymbolRing.topMap`: functionals on a stage as extensions.
* `FilteredAlgebra.SymbolRing.topMap_surjective`, `FilteredAlgebra.SymbolRing.topMap_comp`.
-/

open CategoryTheory Limits Abelian Matrix MulOpposite

universe w v u

noncomputable section

namespace FilteredAlgebra

variable {D : Type v} [Ring D]

/-- Right multiplication by a scalar, as an endomorphism of the ring as a left module. -/
def rightScalar (a : Dᵐᵒᵖ) : ModuleCat.of D D ⟶ ModuleCat.of D D :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton D D a.unop)

theorem rightScalar_apply (a : Dᵐᵒᵖ) (P : D) : (rightScalar a).hom P = P * a.unop :=
  rfl

theorem rightScalar_one : rightScalar (1 : Dᵐᵒᵖ) = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun P => mul_one P)

theorem rightScalar_mul (a b : Dᵐᵒᵖ) :
    rightScalar (a * b) = rightScalar b ≫ rightScalar a :=
  ModuleCat.hom_ext (LinearMap.ext fun P => (mul_assoc P b.unop a.unop).symm)

theorem rightScalar_add (a b : Dᵐᵒᵖ) :
    rightScalar (a + b) = rightScalar a + rightScalar b :=
  ModuleCat.hom_ext (LinearMap.ext fun P => mul_add P a.unop b.unop)

theorem rightScalar_zero : rightScalar (0 : Dᵐᵒᵖ) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun P => mul_zero P)

variable [HasExt.{w} (ModuleCat.{v} D)]

/-- The extensions of a module by the ring. -/
def DualExt (M : ModuleCat.{v} D) (i : ℕ) : Type w :=
  Ext.{w} M (ModuleCat.of D D) i

variable {M N : ModuleCat.{v} D} {i : ℕ}

instance : AddCommGroup (DualExt.{w} M i) :=
  inferInstanceAs (AddCommGroup (Ext.{w} M (ModuleCat.of D D) i))

instance : Module Dᵐᵒᵖ (DualExt.{w} M i) where
  smul a x := Ext.comp x (Ext.mk₀ (rightScalar a)) (add_zero i)
  one_smul x := (congrArg (fun g => Ext.comp x (Ext.mk₀ g) (add_zero i)) rightScalar_one).trans
    (Ext.comp_mk₀_id x)
  mul_smul a b x :=
    ((congrArg (fun g => Ext.comp x (Ext.mk₀ g) (add_zero i)) (rightScalar_mul a b)).trans
      (congrArg (fun y => Ext.comp x y (add_zero i)) (Ext.mk₀_comp_mk₀ _ _).symm)).trans
      (Ext.comp_assoc_of_third_deg_zero x _ _ _).symm
  smul_zero _ := Ext.zero_comp _ _ _ _ _
  smul_add _ _ _ := Ext.add_comp _ _ _ _
  add_smul a b x := (congrArg (fun g => Ext.comp x g (add_zero i))
    ((congrArg Ext.mk₀ (rightScalar_add a b)).trans (Ext.mk₀_add _ _))).trans (Ext.comp_add _ _ _ _)
  zero_smul x := (congrArg (fun g => Ext.comp x g (add_zero i))
    ((congrArg Ext.mk₀ rightScalar_zero).trans (Ext.mk₀_zero _ _))).trans (Ext.comp_zero _ _ _ _ _)

theorem dualExt_smul (a : Dᵐᵒᵖ) (x : DualExt.{w} M i) :
    a • x = Ext.comp x (Ext.mk₀ (rightScalar a)) (add_zero i) :=
  rfl

/-- The extensions by the ring are contravariant in the module. -/
def dualExtMap (f : M ⟶ N) (i : ℕ) : DualExt.{w} N i →ₗ[Dᵐᵒᵖ] DualExt.{w} M i where
  toFun x := Ext.comp (Ext.mk₀ f) x (zero_add i)
  map_add' _ _ := Ext.comp_add _ _ _ _
  map_smul' _ x := (Ext.comp_assoc_of_third_deg_zero _ x _ _).symm

/-- An isomorphism gives one of the extensions by the ring. -/
theorem dualExtMap_surjective (f : M ≅ N) (i : ℕ) :
    Function.Surjective (dualExtMap.{w} f.hom i) := fun x =>
  ⟨Ext.comp (Ext.mk₀ f.inv) x (zero_add i), (Ext.mk₀_comp_mk₀_assoc _ _ _).trans
    ((congrArg (fun g => Ext.comp (Ext.mk₀ g) x (zero_add i)) f.hom_inv_id).trans
      (Ext.mk₀_id_comp x))⟩

namespace SymbolRing

variable {S : Type u} [CommRing S] [IsNoetherianRing S] (F : SymbolRing D S) (t : Stage D)

/-- The iterated class of the presentations of the stages. -/
def stageClass : ∀ m : ℕ, Ext.{w} (F.stageModule t 0) (F.stageModule t m) m
  | 0 => Ext.mk₀ (𝟙 _)
  | m + 1 => (stageClass m).comp (F.shortExact_stageSequence t m).extClass rfl

/-- Functionals on the stage `m` as extensions of degree `m` of the presented module. -/
def topMap (m : ℕ) :
    (((Fin (F.stage t m).rank → D) ⧸ (F.stage t m).sub) →ₗ[D] D) →ₗ[Dᵐᵒᵖ]
      DualExt.{w} (F.stageModule t 0) m where
  toFun φ := (F.stageClass t m).comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero m)
  map_add' φ ψ := by
    rw [ModuleCat.ofHom_add, Ext.mk₀_add, Ext.comp_add]
    rfl
  map_smul' a φ := by
    change _ = Ext.comp _ _ _
    rw [show ModuleCat.ofHom (a • φ) = ModuleCat.ofHom φ ≫ rightScalar a from
      ModuleCat.hom_ext (LinearMap.ext fun x => rfl), ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_third_deg_zero]
    rfl

/-- Every extension is the iterated class followed by an extension of a stage of lower degree. -/
theorem exists_stageClass_comp {i : ℕ} :
    ∀ (m : ℕ) {q : ℕ} (hq : m + q = i) (x : Ext.{w} (F.stageModule t 0) (ModuleCat.of D D) i),
      ∃ y : Ext.{w} (F.stageModule t m) (ModuleCat.of D D) q, (F.stageClass t m).comp y hq = x
  | 0, q, hq, x => by
    obtain rfl : q = i := by omega
    exact ⟨x, Ext.mk₀_id_comp x⟩
  | m + 1, q, hq, x => by
    obtain ⟨y, rfl⟩ := exists_stageClass_comp m (q := q + 1) (by omega) x
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ (F.shortExact_stageSequence t m) _ y
      (ext_free_eq_zero _ _ _) (add_comm 1 q)
    exact ⟨z, Ext.comp_assoc _ _ _ rfl (add_comm 1 q) (by omega)⟩

/-- All extensions come from functionals on the stage of their degree. -/
theorem topMap_surjective (m : ℕ) : Function.Surjective (F.topMap t m) := fun x => by
  obtain ⟨y, rfl⟩ := F.exists_stageClass_comp t m (q := 0) (add_zero m) x
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  exact ⟨φ.hom, rfl⟩

/-- A functional which extends to the free module before gives zero. -/
theorem topMap_comp (m : ℕ) (ψ : (Fin (F.stage t m).rank → D) →ₗ[D] D) :
    F.topMap.{w} t (m + 1) (ψ ∘ₗ (F.stageInclusion t m).hom) = 0 := by
  change (F.stageClass t (m + 1)).comp
    (Ext.mk₀ (F.stageInclusion t m ≫ ModuleCat.ofHom ψ)) (add_zero _) = (0 : Ext.{w} _ _ _)
  rw [stageClass, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ (F.stageInclusion t m)),
    (F.shortExact_stageSequence t m).extClass_comp, Ext.comp_zero, Ext.zero_comp]

end SymbolRing

end FilteredAlgebra
