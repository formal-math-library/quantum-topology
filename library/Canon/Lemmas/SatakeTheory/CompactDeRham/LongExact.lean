import Canon.Lemmas.LanglandsSatake.Semisimple.CompactDeRhamExact
import Canon.Lemmas.SatakeTheory.CompactDeRham.Functorial
import Canon.Lemmas.SatakeTheory.CompactDeRham.Restriction

/-!
# The long exact sequence of compactly supported cohomology

Let `Z` be a piece of a closed subset `Z'` of a smooth proper variety with closed complement `B` in
`Z'`. Extension by zero from `Z`, restriction to `B` and a connecting map, composition with the
class of the sequence `M_Z ⟶ M_{Z'} ⟶ M_B`, form a long exact sequence of compactly supported
cohomology.

## Main definitions

* `SatakeTheory.compactDeRhamConnecting`: the connecting map.

## Main results

* `SatakeTheory.exists_longExactSequence`: exactness everywhere.
-/

universe w v u u₀ t

open CategoryTheory Abelian LanglandsStatement LanglandsSatake

noncomputable section

namespace SatakeTheory

section Dual

variable {k : Type t} [Field k] {V W U P Q S : Type*} [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup U] [Module k V] [Module k W] [Module k U] [Zero S]

/-- Spaces dual to an exact sequence form one. -/
theorem exact_of_duals {a : V →ₗ[k] W} {b : W →ₗ[k] U} (h : Function.Exact a b)
    {F : P → Module.Dual k U} {G : Q → Module.Dual k W} {H : S → Module.Dual k V}
    (hF : Function.Surjective F) (hG : Function.Injective G) (hH : Function.Injective H)
    (h0 : H 0 = 0) {p : P → Q} {q : Q → S} (hp : ∀ x, G (p x) = (F x).comp b)
    (hq : ∀ y, H (q y) = (G y).comp a) : Function.Exact p q := by
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · have hmem : G y ∈ LinearMap.range b.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro w hw
      obtain ⟨v, rfl⟩ := (h w).1 hw
      have h' := hq y
      rw [hy, h0] at h'
      exact (LinearMap.congr_fun h' v).symm
    obtain ⟨ξ, hξ⟩ := hmem
    obtain ⟨x, rfl⟩ := hF ξ
    exact ⟨x, hG ((hp x).trans hξ)⟩
  · rintro ⟨x, rfl⟩
    refine hH ((hq _).trans ?_)
    rw [hp, h0]
    exact LinearMap.ext fun v => by simp [h.apply_apply_eq_zero v]

end Dual

section Degree

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

theorem sub_add_one_add_one (n : ℕ) (j : ℤ) : (n : ℤ) - (j + 1) + 1 = n - j := by ring

/-- Composition of extensions in an integer degree with a class of degree one on the left. -/
def intExtConnecting {A B : C} (x : Ext A B 1) (Y : C) {i i' : ℤ} (h : i + 1 = i') :
    IntExt B Y i →ₗ[k] IntExt A Y i' where
  toFun φ m := if h' : 1 ≤ m.1 then
    x.comp (φ ⟨m.1 - 1, by have := m.2; omega⟩) (show 1 + (m.1 - 1) = m.1 by omega) else 0
  map_add' φ ψ := funext fun m => by by_cases h' : 1 ≤ m.1 <;> simp [h']
  map_smul' r φ := funext fun m => by by_cases h' : 1 ≤ m.1 <;> simp [h']

theorem intExtConnecting_apply {A B : C} (x : Ext A B 1) (Y : C) {i i' : ℤ} (h : i + 1 = i')
    (φ : IntExt B Y i) {p : ℕ} (hp : (p : ℤ) = i) {m : ℕ} (hm : (m : ℤ) = i') (hpm : 1 + p = m) :
    intExtConnecting (k := k) x Y h φ ⟨m, hm⟩ = x.comp (φ ⟨p, hp⟩) hpm := by
  obtain rfl : p = m - 1 := by omega
  exact dif_pos (show 1 ≤ m by omega)

variable {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {w : f ≫ g = 0}
  (hS : (ShortComplex.mk f g w).ShortExact) (O : C) {i i' : ℤ} (h : i + 1 = i')

/-- The class of a short exact sequence. -/
abbrev shortExactClass : Ext X₃ X₁ 1 := hS.extClass

/-- The connecting map vanishes exactly on the extensions that extend. -/
theorem exact_precomp_intExtConnecting :
    Function.Exact (IntExt.precomp (k := k) f O i)
      (intExtConnecting (k := k) (shortExactClass hS) O h) := by
  refine fun φ => ⟨fun hφ => ?_, ?_⟩
  · choose ψ hψ using fun m : {m : ℕ // (m : ℤ) = i} =>
      Ext.contravariant_sequence_exact₁ hS O (φ m) rfl
        ((intExtConnecting_apply (k := k) (shortExactClass hS) O h φ m.2
          (by have := m.2; push_cast; omega) rfl).symm.trans (congrFun hφ _))
    exact ⟨ψ, funext hψ⟩
  · rintro ⟨ψ, rfl⟩
    refine funext fun m => ?_
    simp only [intExtConnecting, IntExt.precomp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact hS.extClass_comp_assoc _
    · rfl

/-- The extensions that vanish on the middle come from the connecting map. -/
theorem exact_intExtConnecting_precomp :
    Function.Exact (intExtConnecting (k := k) (shortExactClass hS) O h)
      (IntExt.precomp (k := k) g O i') := by
  refine fun φ => ⟨fun hφ => ?_, ?_⟩
  · choose ψ hψ using fun m : {m : ℕ // (m : ℤ) = i} =>
      Ext.contravariant_sequence_exact₃ hS O
        (φ ⟨1 + m.1, by have := m.2; push_cast; omega⟩) (congrFun hφ _) rfl
    refine ⟨ψ, funext fun ⟨m, hm⟩ => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · have : Epi g := hS.epi_g
      refine Eq.trans ?_ (Ext.precomp_mk₀_injective_of_epi O g ((congrFun hφ ⟨0, hm⟩).trans
        (map_zero ((Ext.mk₀ g).precomp O (zero_add 0))).symm)).symm
      simp [intExtConnecting]
    · obtain ⟨p, rfl⟩ : ∃ p, m = 1 + p := ⟨m - 1, by omega⟩
      exact (intExtConnecting_apply (shortExactClass hS) O h ψ (by push_cast at hm; omega) hm
        rfl).trans (hψ ⟨p, _⟩)
  · rintro ⟨ψ, rfl⟩
    refine funext fun m => ?_
    simp only [intExtConnecting, IntExt.precomp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact hS.comp_extClass_assoc _ _
    · exact Ext.comp_zero (Ext.mk₀ g) O _ _ _

omit hS in
theorem intExtConnecting_postcomp {A B : C} (x : Ext A B 1) {Y Y' : C} (f : Y ⟶ Y')
    (φ : IntExt B Y i) :
    intExtConnecting (k := k) x Y' h (IntExt.postcomp (k := k) B f i φ) =
      IntExt.postcomp (k := k) A f i' (intExtConnecting (k := k) x Y h φ) := by
  refine funext fun m => ?_
  simp only [intExtConnecting, IntExt.postcomp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
  · simp

omit hS in
theorem intExtConnecting_precomp {A B A' B' : C} (x : Ext A B 1) (x' : Ext A' B' 1) {f : A ⟶ A'}
    {g : B ⟶ B'} (hx : x.comp (Ext.mk₀ g) (add_zero 1) = (Ext.mk₀ f).comp x' (zero_add 1))
    (φ : IntExt B' O i) :
    intExtConnecting (k := k) x O h (IntExt.precomp (k := k) g O i φ) =
      IntExt.precomp (k := k) f O i' (intExtConnecting (k := k) x' O h φ) := by
  refine funext fun m => ?_
  simp only [intExtConnecting, IntExt.precomp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hm
  · refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm.trans ?_
    rw [hx]
    exact Ext.comp_assoc _ _ _ _ _ (by omega)
  · simp

end Degree

section Sheaves

variable {k : Type t} [Field k] {X : TopCat.{u₀}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₀}} [Linear k (SheafOfModules.{u₀} R)]
  [HasExt.{w} (SheafOfModules.{u₀} R)] {A B : Set X} {hA : IsLocallyClosed A}
  {hB : IsLocallyClosed B}
  (x : ∀ M : SheafOfModules.{u₀} R, Ext ((extendByZero hB).obj M) ((extendByZero hA).obj M) 1)
  (hx : ∀ {M N : SheafOfModules.{u₀} R} (f : M ⟶ N),
    (x M).comp (Ext.mk₀ ((extendByZero hA).map f)) (add_zero 1) =
      (Ext.mk₀ ((extendByZero hB).map f)).comp (x N) (zero_add 1))
  (O : SheafOfModules.{u₀} R) (n : ℕ) (j : ℤ)

omit x hx in
/-- Precomposition of dual extensions with a class of degree one. -/
def dualConnecting {M : SheafOfModules.{u₀} R}
    (c : Ext ((extendByZero hB).obj M) ((extendByZero hA).obj M) 1) :
    SupportDual k O M hB n j →ₗ[k] SupportDual k O M hA n (j + 1) :=
  LinearMap.lcomp k _ (intExtConnecting (k := k) c O (sub_add_one_add_one n j))

omit x hx in
theorem dualConnecting_mem_equivariant {M : SheafOfModules.{u₀} R}
    (c : Ext ((extendByZero hB).obj M) ((extendByZero hA).obj M) 1)
    (φ : SupportDual k O M hB n j) (hφ : φ ∈ SupportDual.equivariant O M hB n j) :
    dualConnecting O n j c φ ∈ SupportDual.equivariant O M hA n (j + 1) := fun f b => by
  simp only [dualConnecting, LinearMap.lcomp_apply, intExtConnecting_postcomp]
  exact hφ f _

omit x hx in
/-- The connecting map of equivariant maps given by a class of degree one. -/
def connectingApp {M : SheafOfModules.{u₀} R}
    (c : Ext ((extendByZero hB).obj M) ((extendByZero hA).obj M) 1) :
    SupportDual.equivariant (k := k) O M hB n j →ₗ[k]
      SupportDual.equivariant (k := k) O M hA n (j + 1) :=
  (dualConnecting O n j c).restrict (dualConnecting_mem_equivariant O n j c)

include hx in
theorem connectingApp_naturality {M N : SheafOfModules.{u₀} R} (f : M ⟶ N)
    (φ : (SupportDual.equivariantFunctor k O hB n j).obj M) :
    connectingApp (k := k) O n j (x N) (((SupportDual.equivariantFunctor k O hB n j).map f).hom φ) =
      ((SupportDual.equivariantFunctor k O hA n (j + 1)).map f).hom
        (connectingApp (k := k) O n j (x M) φ) :=
  Subtype.ext (LinearMap.ext fun b => congrArg (φ.1 : _ →ₗ[k] _)
    (intExtConnecting_precomp O _ (x M) (x N) (hx f) b).symm)

/-- The connecting map of equivariant maps given by a natural family of classes of degree one. -/
def equivariantConnecting :
    SupportDual.equivariantFunctor k O hB n j ⟶
      SupportDual.equivariantFunctor k O hA n (j + 1) where
  app M := ModuleCat.ofHom (connectingApp O n j (x M))
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun φ =>
    connectingApp_naturality x hx O n j f φ)

end Sheaves

section Trace

variable {k : Type t} [Field k] {X : TopCat.{u₀}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₀}} [Linear k (SheafOfModules.{u₀} R)]
  [HasExt.{w} (SheafOfModules.{u₀} R)] {A B Z : Set X} {hA : IsLocallyClosed A}
  {hB : IsLocallyClosed B} {hZ : IsLocallyClosed Z} {O : SheafOfModules.{u₀} R} {n : ℕ}
  (τ : Ext O O (2 * n) →ₗ[k] k)
  (hτ : Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ))
  (f : extendByZero (R := R) hA ⟶ extendByZero hZ) (g : extendByZero (R := R) hZ ⟶ extendByZero hB)
  {M : SheafOfModules.{u₀} R} {h0 : f.app M ≫ g.app M = 0}
  (hS : (ShortComplex.mk (f.app M) (g.app M) h0).ShortExact) (j : ℤ)

include hτ

/-- Exactness at the closed complement. -/
theorem exact_equivariantMap_connectingApp :
    Function.Exact ((SupportDual.equivariantMap (k := k) O g n j).app M).hom
      (connectingApp (k := k) O n j (shortExactClass hS)) :=
  exact_of_duals (F := fun x => SupportDual.functional (M := M) τ hZ j x)
    (G := fun x => SupportDual.functional (M := M) τ hB j x)
    (H := fun x => SupportDual.functional (M := M) τ hA (j + 1) x)
    (exact_intExtConnecting_precomp (k := k) hS O (sub_add_one_add_one n j))
    (SupportDual.bijective_functional τ hτ hZ j).2 (SupportDual.bijective_functional τ hτ hB j).1
    (SupportDual.bijective_functional τ hτ hA (j + 1)).1 (map_zero _) (fun _ => rfl) fun _ => rfl

/-- Exactness at the open piece. -/
theorem exact_connectingApp_equivariantMap :
    Function.Exact (connectingApp (k := k) O n j (shortExactClass hS))
      ((SupportDual.equivariantMap (k := k) O f n (j + 1)).app M).hom :=
  exact_of_duals (F := fun x => SupportDual.functional (M := M) τ hB j x)
    (G := fun x => SupportDual.functional (M := M) τ hA (j + 1) x)
    (H := fun x => SupportDual.functional (M := M) τ hZ (j + 1) x)
    (exact_precomp_intExtConnecting (k := k) hS O (sub_add_one_add_one n j))
    (SupportDual.bijective_functional τ hτ hB j).2
    (SupportDual.bijective_functional τ hτ hA (j + 1)).1
    (SupportDual.bijective_functional τ hτ hZ (j + 1)).1 (map_zero _) (fun _ => rfl) fun _ => rfl

end Trace

section Piece

variable {X : TopCat.{u₀}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₀}}
  {Z Z' : Set X} (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (hopen : IsClosed (Z' \ Z))

/-- Restriction of extensions by zero from a closed subset to the rest of a piece. -/
abbrev extendByZeroRest :
    extendByZero (R := R) hZ'.isLocallyClosed ⟶ extendByZero hopen.isLocallyClosed :=
  extendByZeroTrans hZ'.isLocallyClosed hopen.isLocallyClosed
    (by rw [coborder_eq_univ_iff.2 hZ', coborder_eq_univ_iff.2 hopen])
    (closure_mono Set.sdiff_subset)

theorem extendByZeroOpen_rest (M : SheafOfModules.{u₀} R) :
    (extendByZeroOpen hZ hZ' hopen).app M ≫ (extendByZeroRest hZ' hopen).app M = 0 :=
  comp_eq_zero_of_disjoint (Set.disjoint_left.2 fun _ hx hx' => hx'.2 hx)

variable (hsub : Z ⊆ Z')

include hsub in
/-- An open piece of a closed subset and the rest give a short exact sequence. -/
theorem shortExact_piece (M : SheafOfModules.{u₀} R) :
    (ShortComplex.mk _ _ (extendByZeroOpen_rest hZ hZ' hopen M)).ShortExact :=
  shortExact_of_isCanonical (isCanonical_extendByZeroOpen hZ hZ' hopen)
    (isCanonical_extendByZeroTrans _ _) (Set.disjoint_left.2 fun _ hx hx' => hx'.2 hx)
    (Set.union_sdiff_cancel hsub)

variable [HasExt.{w} (SheafOfModules.{u₀} R)]

theorem shortExactClass_piece_naturality {M N : SheafOfModules.{u₀} R} (f : M ⟶ N) :
    (shortExactClass (shortExact_piece hZ hZ' hopen hsub M)).comp
        (Ext.mk₀ ((extendByZero hZ).map f)) (add_zero 1) =
      (Ext.mk₀ ((extendByZero hopen.isLocallyClosed).map f)).comp
        (shortExactClass (shortExact_piece hZ hZ' hopen hsub N)) (zero_add 1) :=
  (shortExact_piece hZ hZ' hopen hsub M).extClass_naturality
    (shortExact_piece hZ hZ' hopen hsub N)
    { τ₁ := (extendByZero hZ).map f
      τ₂ := (extendByZero hZ'.isLocallyClosed).map f
      τ₃ := (extendByZero hopen.isLocallyClosed).map f
      comm₁₂ := (extendByZeroOpen hZ hZ' hopen).naturality f
      comm₂₃ := (extendByZeroRest hZ' hopen).naturality f }

end Piece

attribute [local instance] SheafOfModules.hasExt

open AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] {Z Z' : Set X.left} (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z')
  (hopen : IsClosed (Z' \ Z)) (hsub : Z ⊆ Z')

/-- The connecting map from the compactly supported cohomology of the rest to that of the piece. -/
def compactDeRhamConnecting (j : ℤ) :
    compactDeRham X hopen.isLocallyClosed j ⟶ compactDeRham X hZ (j + 1) :=
  moduleProductMap fun n => equivariantConnecting (k := k) (R := differentialOperatorSheaf X)
    (fun M => shortExactClass (shortExact_piece hZ hZ' hopen hsub M))
    (shortExactClass_piece_naturality hZ hZ' hopen hsub) (structureModuleOfDim X n) n j

variable [IsAlgClosed k]

/-- The classes of the rest that come from the closed subset are those with zero connecting map. -/
theorem exact_restrictionToRest_connecting (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (j : ℤ) : Function.Exact ((restrictionToRest X hZ' hopen j).app M).hom
      ((compactDeRhamConnecting X hZ hZ' hopen hsub j).app M).hom := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  have key := fun n => (exists_perfect_trace_self (holonomicComplexes X)
    (holonomicComplexes_shift_structureModuleOfDim X) (hasNatDuality_structureModuleOfDim X)
      n).elim fun τ hτ => exact_equivariantMap_connectingApp τ hτ (extendByZeroOpen hZ hZ' hopen)
        (extendByZeroRest hZ' hopen) (shortExact_piece hZ hZ' hopen hsub M) j
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx using fun n => (key n (y n)).1 (congrFun hy n)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun n => (key n _).2 ⟨x n, rfl⟩

/-- The classes of the piece that vanish on the closed subset are the values of the connecting
map. -/
theorem exact_connecting_compactDeRhamMap (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (j : ℤ) : Function.Exact ((compactDeRhamConnecting X hZ hZ' hopen hsub j).app M).hom
      ((compactDeRhamMap X hZ hZ' hopen (j + 1)).app M).hom := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  have key := fun n => (exists_perfect_trace_self (holonomicComplexes X)
    (holonomicComplexes_shift_structureModuleOfDim X) (hasNatDuality_structureModuleOfDim X)
      n).elim fun τ hτ => exact_connectingApp_equivariantMap τ hτ (extendByZeroOpen hZ hZ' hopen)
        (extendByZeroRest hZ' hopen) (shortExact_piece hZ hZ' hopen hsub M) j
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx using fun n => (key n (y n)).1 (congrFun hy n)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun n => (key n _).2 ⟨x n, rfl⟩

/-- **The long exact sequence of compactly supported cohomology** of an open piece `Z` of a closed
subset `Z'` and the rest `B`: there are maps `H_c^j(B, -) ⟶ H_c^{j+1}(Z, -)`, natural in the module,
that make the sequence of extension by zero and restriction exact everywhere. -/
theorem exists_longExactSequence (hsub : Z ⊆ Z') :
    ∃ δ : ∀ j : ℤ, compactDeRham X hopen.isLocallyClosed j ⟶ compactDeRham X hZ (j + 1),
      ∀ (j : ℤ) (M : SheafOfModules.{u} (differentialOperatorSheaf X)),
        Function.Exact ((compactDeRhamMap X hZ hZ' hopen j).app M).hom
            ((restrictionToRest X hZ' hopen j).app M).hom ∧
          Function.Exact ((restrictionToRest X hZ' hopen j).app M).hom ((δ j).app M).hom ∧
            Function.Exact ((δ j).app M).hom
              ((compactDeRhamMap X hZ hZ' hopen (j + 1)).app M).hom :=
  ⟨compactDeRhamConnecting X hZ hZ' hopen hsub, fun j M =>
    ⟨exact_compactDeRhamMap_restriction X hZ hZ' hopen hsub j M,
      exact_restrictionToRest_connecting X hZ hZ' hopen hsub M j,
      exact_connecting_compactDeRhamMap X hZ hZ' hopen hsub M j⟩⟩

end SatakeTheory
