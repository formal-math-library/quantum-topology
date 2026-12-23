import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightSupported
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateSemipurity
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaApex
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaCount

/-!
# Classes that die at the apex of a quasi-minuscule Schubert variety

Let `θ` be quasi-minuscule, `A = IC_θ` in the part of dimension `n` of the ambient scheme and `c`
a class of degree `2` whose products are injective on the classes of `A` up to the middle degree.
The classes of `A` of degree at least `n` and the multiples of `c` below pair to zero with
everything that factors through the apex, they are detected by the trace, and they are at least as
many as the translations of the orbit.

## Main results

* `SatakeTheory.exists_classes_apex`: the classes and the count.
* `SatakeTheory.exists_trace_detecting`: the trace.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
  Topology DerivedGeometry ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement
  LanglandsSatake SatakePackage.LanglandsSatake Semipurity Module

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

/-- A count in shifted degrees: the degrees below the middle `n` are shifted by two, and what is
lost is made up by the middle degree. -/
theorem sum_range_le_of_shift {n : ℕ} {f g h : ℕ → ℕ} (hgh : ∀ r, g r ≤ h r) (hgn : g n = 0)
    (hodd : ∀ r, Odd (r + n) → g r = 0) (hf : ∀ r, n ≤ r → h r ≤ f r)
    (hf' : ∀ r, r + 2 < n → h r ≤ f (r + 2)) (hmono : ∀ r, r + 2 = n → h r ≤ h n) :
    ∑ r ∈ Finset.range (2 * n + 1), g r ≤ ∑ r ∈ Finset.range (2 * n + 1), f r := by
  rw [show 2 * n + 1 = n + (n + 1) by omega, Finset.sum_range_add g, Finset.sum_range_add f,
    Finset.sum_range_succ' (fun i => g (n + i)), Finset.sum_range_succ' (fun i => f (n + i))]
  have htail : ∑ i ∈ Finset.range n, g (n + (i + 1)) ≤ ∑ i ∈ Finset.range n, f (n + (i + 1)) :=
    Finset.sum_le_sum fun i _ => (hgh _).trans (hf _ (by omega))
  simp only [add_zero, hgn]
  match n with
  | 0 => simp
  | 1 =>
    have := hodd 0 (by norm_num)
    simp only [Finset.sum_range_one] at *
    omega
  | m + 2 =>
    have h₁ : g (m + 1) = 0 := hodd _ ⟨m + 1, by omega⟩
    have h₂ : ∑ i ∈ Finset.range (m + 1), g i ≤ ∑ i ∈ Finset.range (m + 1), h i :=
      Finset.sum_le_sum fun i _ => hgh i
    have h₃ : ∑ i ∈ Finset.range m, h i ≤ ∑ i ∈ Finset.range m, f (i + 1 + 1) :=
      Finset.sum_le_sum fun i hi => hf' i (by have := Finset.mem_range.1 hi; omega)
    rw [Finset.sum_range_succ g, h₁, Finset.sum_range_succ' f (m + 1),
      Finset.sum_range_succ' (fun i => f (i + 1)) m]
    rw [Finset.sum_range_succ h m] at h₂
    have := hf (m + 2) le_rfl
    have := hmono m rfl
    omega

section Shift

variable {k : Type*} [Field k] {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt.{u} C]
  {B A : C}

/-- Everything from degree `n` on and the products with `c` below: their dimensions are those of
the classes, shifted by two below `n`. -/
theorem exists_submodule_comp {n : ℕ} (c : Ext.{u} B B 2)
    (hinj : ∀ r r' (h : 2 + r = r'), r' ≤ n →
      Function.Injective fun x : Ext.{u} B A r => c.comp x h)
    (hfin : ∀ r, Module.Finite k (Ext.{u} B A r)) :
    ∃ V : ∀ r, Submodule k (Ext.{u} B A r),
      (∀ r, r < n → ∀ x ∈ V r,
        x = 0 ∨ ∃ i, ∃ y : Ext.{u} B A i, ∃ h : 2 + i = r, c.comp y h = x) ∧
      (∀ r, n ≤ r → finrank k (Ext.{u} B A r) ≤ finrank k (V r)) ∧
      (∀ r, r + 2 < n → finrank k (Ext.{u} B A r) ≤ finrank k (V (r + 2))) ∧
      ∀ r, r + 2 = n → finrank k (Ext.{u} B A r) ≤ finrank k (Ext.{u} B A n) := by
  let V : ∀ r, Submodule k (Ext.{u} B A r) := fun r => if n ≤ r then ⊤ else
    if h : 2 ≤ r then LinearMap.range (c.precompOfLinear k A (Nat.add_sub_of_le h)) else ⊥
  refine ⟨V, fun r hr x hx => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [V] at hx
    split_ifs at hx with h₁ h₂
    · omega
    · obtain ⟨y, rfl⟩ := hx
      exact Or.inr ⟨_, y, Nat.add_sub_of_le h₂, rfl⟩
    · exact Or.inl ((Submodule.mem_bot k).1 hx)
  · rw [show V r = ⊤ from if_pos hr, finrank_top]
  · rw [show V (r + 2) = LinearMap.range (c.precompOfLinear k A
      (Nat.add_sub_of_le (Nat.le_add_left 2 r))) from
        (if_neg (not_le.2 hr)).trans (dif_pos (Nat.le_add_left 2 r))]
    exact (LinearMap.finrank_range_of_inj (f := c.precompOfLinear k A
      (Nat.add_sub_of_le (Nat.le_add_left 2 r))) (hinj (r + 2 - 2) (r + 2)
        (Nat.add_sub_of_le (Nat.le_add_left 2 r)) hr.le)).ge
  · subst hr
    exact LinearMap.finrank_le_finrank_of_injective
      (f := c.precompOfLinear k A (add_comm 2 r)) (hinj r (r + 2) (add_comm 2 r) le_rfl)

omit [Linear k C] in
/-- A retract of an object without extensions has none, and so have the images under a functor. -/
theorem subsingleton_ext_of_retract {D : Type*} [Category D] (F : D ⥤ C) {O O' : D} {s : O ⟶ O'}
    {r : O' ⟶ O} (h : s ≫ r = 𝟙 O) {q : ℕ} [Subsingleton (Ext.{u} (F.obj O') A q)] :
    Subsingleton (Ext.{u} (F.obj O) A q) := by
  refine subsingleton_of_forall_eq 0 fun w => ?_
  have h' := Ext.mk₀_comp_mk₀_assoc (F.map s) (F.map r) w
  rw [← F.map_comp, h, F.map_id, Ext.mk₀_id_comp, Subsingleton.elim ((Ext.mk₀ _).comp w _) 0,
    Ext.comp_zero] at h'
  exact h'.symm

end Shift

/-- Of a product over all dimensions of the classes out of `O n'` the factor in dimension `n`
remains, when the others have no classes. -/
theorem nonempty_linearEquiv_moduleProduct {k : Type u} [Field k] {C : Type*} [Category C]
    [Abelian C] [Linear k C] [HasExt.{u} C] {O : ℕ → C} {M : C} {n p : ℕ} {e : ℤ}
    (hp : (p : ℤ) = n + e) (h : ∀ n', n' ≠ n → ∀ j, Subsingleton (Ext.{u} (O n') M j)) :
    Nonempty ((moduleProduct fun n' => IntExt.functor (C := C) k (O n') ((n' : ℤ) + e)).obj M ≃ₗ[k]
      Ext.{u} (O n) M p) := by
  let π : (∀ n' : ℕ, IntExt (O n') M ((n' : ℤ) + e)) →ₗ[k] Ext.{u} (O n) M p :=
    (LinearMap.proj (⟨p, hp⟩ : { m : ℕ // (m : ℤ) = n + e })) ∘ₗ
      LinearMap.proj (φ := fun n' : ℕ => IntExt (O n') M ((n' : ℤ) + e)) n
  refine ⟨LinearEquiv.ofBijective π ⟨fun a b hab => funext fun n' => funext fun m => ?_,
    fun x => ?_⟩⟩
  · by_cases hn : n' = n
    · subst hn
      obtain ⟨m, hm⟩ := m
      obtain rfl : m = p := by omega
      exact hab
    · have := h n' hn m.1
      exact Subsingleton.elim _ _
  · refine ⟨Pi.single n fun m => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := m
      obtain rfl : m = p := by omega
      exact x
    · exact congrFun (Pi.single_eq_same (M := fun n' : ℕ => IntExt (O n') M ((n' : ℤ) + e)) n _) _

section Parts

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf Z)} {n : ℕ}
  (hM : ∀ x, x ∉ dimensionLocus Z n →
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Z) x).obj M))

include hM

/-- A module in one dimension has no classes out of the parts of the other dimensions. -/
theorem subsingleton_ext_structureModuleOfDim_left_of_ne {n' : ℕ} (h : n' ≠ n) (j : ℕ) :
    Subsingleton (Ext.{u} (structureModuleOfDim Z n') M j) := by
  obtain ⟨U, hd, hc⟩ := Semipurity.exists_opens_compl_dimensionLocus (X := Z) n
  exact subsingleton_of_forall_eq 0 (ext_eq_zero_of_disjoint_stalks hd hc
    (fun x hx => isZero_stalkAb_sectionsSupportedIn _
      fun hx' => h (dimensionLocus_unique hx' hx)) j _ hM)

variable [CharZero k]

/-- The cohomology of a module in dimension `n` consists of its classes out of `O_n`. -/
theorem nonempty_linearEquiv_pointPushforward {e : ℤ} {p : ℕ} (hp : (p : ℤ) = n + e) :
    Nonempty ((pointPushforward Z e).obj M ≃ₗ[k] Ext.{u} (structureModuleOfDim Z n) M p) :=
  nonempty_linearEquiv_moduleProduct hp
    fun _ h => subsingleton_ext_structureModuleOfDim_left_of_ne hM h

/-- A module in dimension `n` has no cohomology below degree `-n`. -/
theorem subsingleton_pointPushforward_of_lt {e : ℤ} (he : (n : ℤ) + e < 0) :
    Subsingleton ((pointPushforward Z e).obj M) :=
  ⟨fun a b => funext fun n' => funext fun m => by
    rcases eq_or_ne n' n with rfl | h
    · have := m.2; omega
    · exact (subsingleton_ext_structureModuleOfDim_left_of_ne hM h m.1).elim _ _⟩

end Parts

section Point

variable {k : Type u} [Field k] [CharZero k] {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]

/-- A class of degree below `2n` out of `O_n` supported at a point vanishes. -/
theorem subsingleton_ext_extendByZero_structureModuleOfDim [NoetherianSpace Z.left]
    {T : Set Z.left} (hT : IsLocallyClosed T) {n : ℕ} (hTn : T ⊆ dimensionLocus Z n)
    (hdim : topologicalKrullDim T ≤ (0 : ℕ)) {q : ℕ} (hq : q < 2 * n) :
    Subsingleton (Ext.{u} ((extendByZero hT).obj (structureModuleOfDim Z n))
      (structureModuleOfDim Z n) q) := by
  have := subsingleton_ext_of_topologicalKrullDim_le hT hTn hdim (q := q) (e := 0) (by omega)
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_structureModuleOfDim (k := k)
    (M := structureModule Z) hT hTn q
  have := e.toEquiv.subsingleton
  exact subsingleton_ext_of_retract (extendByZero hT) (sectionsSupportedInι_retraction_self n)

/-- The classes from degree `n` on and the products with `c` below pair to zero with what factors
through a point, when the extensions there by `O_n` vanish up to degree `n`. -/
theorem exists_submodule_apex [NoetherianSpace Z.left] {T : Set Z.left} (hT : IsClosed T) {n : ℕ}
    (hTn : T ⊆ dimensionLocus Z n) (hdim : topologicalKrullDim T ≤ (0 : ℕ))
    {A : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hvan : ∀ q, q ≤ n → Subsingleton
      (Ext.{u} ((extendByZero hT.isLocallyClosed).obj A) (structureModuleOfDim Z n) q))
    (c : Ext.{u} (structureModuleOfDim Z n) (structureModuleOfDim Z n) 2)
    (hinj : ∀ r r' (h : 2 + r = r'), r' ≤ n →
      Function.Injective fun x : Ext.{u} (structureModuleOfDim Z n) A r => c.comp x h)
    (hfin : ∀ r, Module.Finite k (Ext.{u} (structureModuleOfDim Z n) A r)) :
    ∃ V : ∀ r, Submodule k (Ext.{u} (structureModuleOfDim Z n) A r),
      (∀ r q (hrq : r + q = 2 * n), ∀ x ∈ V r,
        ∀ ψ : Ext.{u} ((extendByZero hT.isLocallyClosed).obj A) (structureModuleOfDim Z n) q,
          x.comp ((Ext.mk₀ (restrictToClosed A hT)).comp ψ (zero_add q)) hrq = 0) ∧
      (∀ r, n ≤ r → finrank k (Ext.{u} (structureModuleOfDim Z n) A r) ≤ finrank k (V r)) ∧
      (∀ r, r + 2 < n →
        finrank k (Ext.{u} (structureModuleOfDim Z n) A r) ≤ finrank k (V (r + 2))) ∧
      ∀ r, r + 2 = n → finrank k (Ext.{u} (structureModuleOfDim Z n) A r) ≤
        finrank k (Ext.{u} (structureModuleOfDim Z n) A n) := by
  obtain ⟨V, hV, h⟩ := exists_submodule_comp (k := k) c hinj hfin
  refine ⟨V, fun r q hrq x hx ψ => ?_, h⟩
  rcases le_or_gt n r with hr | hr
  · have := hvan q (by omega)
    rw [Subsingleton.elim ψ 0, Ext.comp_zero, Ext.comp_zero]
  obtain rfl | ⟨i, y, hi, rfl⟩ := hV r hr x hx
  · rw [Ext.zero_comp]
  have := subsingleton_ext_extendByZero_structureModuleOfDim hT.isLocallyClosed hTn hdim
    (q := i + q) (by omega)
  rw [Ext.comp_assoc c y _ hi (rfl : i + q = i + q) (by omega),
    ← Ext.comp_assoc_of_second_deg_zero, Strata.comp_restrictToClosed_eq,
    Ext.comp_assoc _ _ ψ (zero_add i) rfl (by omega),
    Subsingleton.elim (Ext.comp (Strata.restrictedClass hT.isLocallyClosed y) ψ rfl) 0,
    Ext.comp_zero, Ext.comp_zero]

/-- Poincaré duality as a trace detecting the classes out of `O_n`. -/
theorem exists_trace_detecting [IsAlgClosed k] [IsProper Z.hom] (n : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hA : IsHolonomicDModule A) :
    ∃ τ : Ext.{u} (structureModuleOfDim Z n) (structureModuleOfDim Z n) (2 * n) →ₗ[k] k,
      ∀ r q (hrq : r + q = 2 * n), ∀ x : Ext.{u} (structureModuleOfDim Z n) A r,
        (∀ β : Ext.{u} A (structureModuleOfDim Z n) q, τ (x.comp β hrq) = 0) → x = 0 := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨τ, hτ⟩ := exists_perfect_trace Z n
  refine ⟨τ, fun r q hrq x hx => (hτ A hA r q hrq).1 (LinearMap.ext fun β => (hx β).trans ?_)⟩
  simp only [LinearMap.comp_apply, map_zero, LinearMap.zero_apply]

end Point

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG

open MatrixRealisation

variable {θ : X →+ ℤ} (hθ : P.IsDominant θ) (ρ : MatrixRealisation k H) {N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsIntersectionCohomology P N θ A) {n : ℕ}
  (hn : ρ.schubertVariety P N θ ⊆ dimensionLocus (ρ.latticeAmbient N k) n)

include hθ hA hn in
/-- The intersection cohomology of a Schubert variety lives in its dimension. -/
theorem isZero_stalkAb_of_notMem_dimensionLocus {x : (ρ.latticeAmbient N k).left}
    (hx : x ∉ dimensionLocus (ρ.latticeAmbient N k) n) :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf (ρ.latticeAmbient N k)) x).obj A) :=
  have hcl := ρ.closure_schubertCell hG P (N := N) hθ
  Semipurity.isZero_stalkAb_of_isZeroOn
      (V := ⟨(ρ.schubertVariety P N θ)ᶜ, isClosed_closure.isOpen_compl⟩)
      (fun W hW => hA.2.isZeroOn W (hW.trans fun _ hy h => hy (hcl ▸ h))) fun h => hx (hn h)

include hθ hA hn in
/-- The classes of `IC_θ` out of `O_n` are finite. -/
theorem finite_ext_structureModuleOfDim_left (r : ℕ) :
    Module.Finite k (Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r) :=
  have := (card_translations_le_finrank_pointPushforward hG P ρ hθ hA ((r : ℤ) - n)).1
  Module.Finite.equiv (nonempty_linearEquiv_pointPushforward
    (fun _ => isZero_stalkAb_of_notMem_dimensionLocus hG P hθ ρ hA hn)
    (e := (r : ℤ) - n) (p := r) (by omega)).some

include hθ hA hn in
/-- **The count below the middle shifted by two**: bounds on `f` by the classes of `A`, shifted by
two below the middle degree, bound the translations of the orbit. -/
theorem card_translations_le_sum_range (h0 : θ ≠ 0) (hcone : P.DominanceLE 0 θ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) (f : ℕ → ℕ)
    (hf : ∀ r, n ≤ r →
      finrank k (Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r) ≤ f r)
    (hf' : ∀ r, r + 2 < n →
      finrank k (Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r) ≤ f (r + 2))
    (hmono : ∀ r, r + 2 = n →
      finrank k (Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r) ≤
        finrank k (Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A n)) :
    Nat.card {l : X →+ ℤ // P.grassmannianPoint l ∈ P.arcOrbit θ} ≤
      ∑ r ∈ Finset.range (2 * n + 1), f r := by
  classical
  have : Algebra.Smooth k H := hG.1
  have hS := IsIntersectionCohomology.isSatakeModule hG P ρ hθ hA
  have hAn := fun x => isZero_stalkAb_of_notMem_dimensionLocus hG P hθ ρ hA hn (x := x)
  let h : ℕ → ℕ := fun r =>
    finrank k (Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r)
  let g : ℕ → ℕ := fun r => Nat.card
    {l : X →+ ℤ // P.grassmannianPoint l ∈ P.arcOrbit θ ∧ l P.twoRho = (r : ℤ) - n}
  have hcard := card_translations_le_finrank_pointPushforward hG P ρ hθ hA
  have hequiv : ∀ r : ℕ, Nonempty ((pointPushforward (ρ.latticeAmbient N k) ((r : ℤ) - n)).obj A
      ≃ₗ[k] Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r) := fun r =>
    nonempty_linearEquiv_pointPushforward hAn (by omega)
  have hgh : ∀ r, g r ≤ h r := fun r =>
    (hcard _).2.trans_eq (hequiv r).some.finrank_eq
  have hL : {l : X →+ ℤ | P.grassmannianPoint l ∈ P.arcOrbit θ}.Finite :=
    (P.finite_setOf_grassmannianPoint_mem_closure hG
      (fun m hm => P.closure_arcOrbit_eq hG hm) hθ).subset fun l hl => subset_closure hl
  have hrange : ∀ l, P.grassmannianPoint l ∈ P.arcOrbit θ →
      0 ≤ (n : ℤ) + l P.twoRho ∧ l P.twoRho ≤ (n : ℤ) := fun l hl => by
    have hpos : 0 < finrank k
        ((pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A) := by
      have : Finite {l' : X →+ ℤ //
          P.grassmannianPoint l' ∈ P.arcOrbit θ ∧ l' P.twoRho = l P.twoRho} :=
        Set.Finite.to_subtype (hL.subset fun _ h => h.1)
      have : Nonempty {l' : X →+ ℤ //
          P.grassmannianPoint l' ∈ P.arcOrbit θ ∧ l' P.twoRho = l P.twoRho} := ⟨⟨l, hl, rfl⟩⟩
      exact Nat.card_pos.trans_le (hcard _).2
    have h0' : 0 ≤ (n : ℤ) + l P.twoRho := not_lt.1 fun hlt => by
      have := subsingleton_pointPushforward_of_lt hAn hlt
      rw [finrank_zero_of_subsingleton] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = n + l P.twoRho := ⟨_, Int.toNat_of_nonneg h0'⟩
    refine ⟨h0', not_lt.1 fun hlt => ?_⟩
    have := LanglandsSatake.subsingleton_ext_structureModuleOfDim (ρ.latticeAmbient N k) hS.1
      (n := n) (j := p) (by omega)
    rw [(nonempty_linearEquiv_pointPushforward hAn hp).some.finrank_eq,
      finrank_zero_of_subsingleton] at hpos
    exact lt_irrefl 0 hpos
  have hsum : Nat.card {l : X →+ ℤ // P.grassmannianPoint l ∈ P.arcOrbit θ} ≤
      ∑ r ∈ Finset.range (2 * n + 1), g r := by
    refine le_of_eq ((Nat.card_eq_card_finite_toFinset hL).trans ?_)
    rw [Finset.card_eq_sum_card_fiberwise (f := fun l : X →+ ℤ => ((n : ℤ) + l P.twoRho).toNat)
      (t := Finset.range (2 * n + 1)) fun l hl => Finset.mem_coe.2 (Finset.mem_range.2 (by
        have := hrange l (hL.mem_toFinset.1 hl)
        dsimp only
        omega))]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine (Nat.subtype_card _ fun l => ?_).symm
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine and_congr_right fun hl => ?_
    have := hrange l hl
    omega
  refine hsum.trans (sum_range_le_of_shift (h := h) hgh ?_ (fun r hr => ?_) hf hf' hmono)
  · refine Nat.card_eq_zero.2 (Or.inl ⟨fun l => ?_⟩)
    obtain ⟨z, hz0, hz⟩ := exists_twoRho_eq_two_mul_of_mem_arcOrbit hG P h0 hθ hcone hmin l.2.1
    exact hz0 (by have := l.2.2; omega)
  · refine Nat.card_eq_zero.2 (Or.inl ⟨fun l => ?_⟩)
    obtain ⟨z, -, hz⟩ := exists_twoRho_eq_two_mul_of_mem_arcOrbit hG P h0 hθ hcone hmin l.2.1
    obtain ⟨w, hw⟩ := hr
    have := l.2.2
    omega

variable (hcone : P.DominanceLE 0 θ) (h0 : θ ≠ 0) {T : Set (ρ.latticeAmbient N k).left}
  (hT0 : T ⊆ ρ.schubertCell P N 0)

include hθ hA hn hcone h0 hT0 in
/-- The apex lies in the dimension of the Schubert variety and is a point. -/
theorem subset_dimensionLocus_and_topologicalKrullDim_le_zero :
    T ⊆ dimensionLocus (ρ.latticeAmbient N k) n ∧ topologicalKrullDim T ≤ ((0 : ℕ) : ℕ) := by
  have hd0 : P.IsDominant 0 := fun x _ => le_rfl
  have hcl := ρ.closure_schubertCell hG P (N := N) hθ
  have hbd := ρ.schubertCell_subset_closure_boundary hG P hθ hA.1 hd0 hcone h0.symm
  refine ⟨hT0.trans fun x hx => hn (by
    rw [← hcl]
    exact closure_minimal Set.sdiff_subset isClosed_closure (hbd hx)), ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact (Order.krullDim_eq_bot_iff.2 ⟨fun C =>
      C.isIrreducible'.nonempty.elim fun x _ => x.2.elim⟩).trans_le bot_le
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨y, hy⟩ := nonempty_inter_closedPoints ⟨x, hT0 hx⟩
    (ρ.isLocallyClosed_schubertCell P 0)
  exact ((IsEmbedding.inclusion (hT0.trans Set.sdiff_subset)).isInducing.topologicalKrullDim_le
    ).trans (ρ.topologicalKrullDim_schubertVariety_le hG P hd0
      ⟨y, (ρ.schubertCell_inter_closedPoints hG P hd0).subset hy⟩ (by simp))

include hθ hA hn hcone h0 hT0 in
/-- Up to the middle degree the extensions of `IC_θ` by `O_n` with supports at the apex vanish. -/
theorem subsingleton_ext_apex (hT : IsLocallyClosed T) {q : ℕ} (hq : q ≤ n) :
    Subsingleton (Ext.{u} ((extendByZero hT).obj A)
      (structureModuleOfDim (ρ.latticeAmbient N k) n) q) := by
  have hd0 : P.IsDominant 0 := fun x _ => le_rfl
  obtain ⟨hTn, hdim⟩ :=
    subset_dimensionLocus_and_topologicalKrullDim_le_zero hG P hθ ρ hA hn hcone h0 hT0
  have := ρ.vanishBelow_of_subset_schubertCell hG P hd0 hA.2.isHolonomic.isCoherent
    (IsIntersectionCohomology.isSatakeModule hG P ρ hθ hA).2.2 isClosed_closure
    (ρ.schubertCell_subset_closure_boundary hG P hθ hA.1 hd0 hcone h0.symm)
    (fun Q hQ hQC => (hA.2.eq_zero hQ hQC).2) hT hT0 hTn hdim (b := n + 1) (by simp) hT q
    (by omega)
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_structureModuleOfDim (k := k) (M := A) hT hTn q
  exact e.toEquiv.subsingleton

include hθ hA hn hcone h0 hT0 in
/-- **The classes dying at the apex.** There are classes of `IC_θ` out of `O_n` that
pair to zero with everything factoring through a closed subset of the cell of `0` and are at
least as many as the translations of the orbit of `θ`. The hypothesis on `c` is that its products
are injective up to the middle degree. -/
theorem exists_classes_apex
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ)
    (c : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n)
      (structureModuleOfDim (ρ.latticeAmbient N k) n) 2)
    (hinj : ∀ r r' (h : 2 + r = r'), r' ≤ n → Function.Injective
      fun x : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r => c.comp x h)
    (hT : IsClosed T) :
    ∃ V : ∀ r, Submodule k (Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) n) A r),
      (∀ r q (hrq : r + q = 2 * n), ∀ x ∈ V r,
        ∀ ψ : Ext.{u} ((extendByZero hT.isLocallyClosed).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q,
          x.comp ((Ext.mk₀ (restrictToClosed A hT)).comp ψ (zero_add q)) hrq = 0) ∧
      Nat.card {l : X →+ ℤ // P.grassmannianPoint l ∈ P.arcOrbit θ} ≤
        ∑ r ∈ Finset.range (2 * n + 1), finrank k (V r) := by
  have : Algebra.Smooth k H := hG.1
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  obtain ⟨hTn, hdim⟩ :=
    subset_dimensionLocus_and_topologicalKrullDim_le_zero hG P hθ ρ hA hn hcone h0 hT0
  obtain ⟨V, hV, hf, hf', hmono⟩ := exists_submodule_apex hT hTn hdim
    (fun q hq => subsingleton_ext_apex hG P hθ ρ hA hn hcone h0 hT0 hT.isLocallyClosed hq) c hinj
    (finite_ext_structureModuleOfDim_left hG P hθ ρ hA hn)
  exact ⟨V, hV,
    card_translations_le_sum_range hG P hθ ρ hA hn h0 hcone hmin _ hf hf' hmono⟩

end SatakePackage.SatakeTheory

end
