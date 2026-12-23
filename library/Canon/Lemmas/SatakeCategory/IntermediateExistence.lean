/-
Intermediate extensions as minimal submodules.
-/
import Canon.ClassicalLanglands.DModule.IntermediateExtension
import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicSerre
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure

/-!
# Intermediate extensions exist inside holonomic modules determined off the boundary

Let `B` be a holonomic D-module vanishing off the closure of a locally closed set `Y`, with no
section supported on the boundary of `Y` and equal to the delta module near each point of `Y`, as
the direct image of `O_Y` is. Holonomic modules have finite length, so there is a least submodule
with the restriction of `B` to the complement of the boundary; it is the intermediate extension of
`O_Y`. No duality is used.

## Main results

* `ClassicalLanglands.exists_minimal_subobject`: the least submodule.
* `ClassicalLanglands.exists_isIntermediateExtensionOfStructure_of_holonomic`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A section killed by a map is a section of its kernel. -/
theorem exists_kernel_app_eq {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ N)
    (V : X.left.Opens) {s : dSections M V} (hs : g.val.app (op V) s = 0) :
    ∃ t, (kernel.ι g).val.app (op V) t = s := by
  let C := cokernel (kernel.ι g)
  let π : M ⟶ C := cokernel.π (kernel.ι g)
  let d : C ⟶ N := Abelian.factorThruCoimage g
  have hd : Mono d := inferInstanceAs (Mono (Abelian.factorThruCoimage g))
  have hfac : π ≫ d = g := Abelian.coimage.fac g
  have hse : (ShortComplex.mk (kernel.ι g) π (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have h0 : π.val.app (op V) s = 0 := by
    refine app_injective_of_mono d V ?_
    rw [map_zero]
    exact (congrArg (fun f : M ⟶ N => f.val.app (op V) s) hfac).trans hs
  exact (exact_sections_of_shortExact hse V s).1 h0

variable [CharZero k] [Smooth X.hom] [CompactSpace X.left]

/-- Inside a holonomic module there is a least quasi-coherent submodule with all sections on the
opens below `W`; none of its quotients vanishes on `W`. -/
theorem exists_minimal_subobject {B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hB : IsHolonomicDModule B) (W : X.left.Opens) :
    ∃ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (ι : M ⟶ B), Mono ι ∧
      IsHolonomicDModule M ∧ (∀ V ≤ W, Function.Bijective (ι.val.app (op V))) ∧
      ∀ N, isQuasicoherentDModule X N → IsZeroOn N W → ∀ g : M ⟶ N, g = 0 := by
  let B' : DModule X := ⟨B, hB.1.1⟩
  have : IsArtinianObject B' := hB.hasFiniteLengthDModule.choose_spec.2
  let p : Subobject B' → Prop := fun P =>
    ∀ V ≤ W, Function.Surjective (P.arrow.hom.val.app (op V))
  have htop : ∃ P, p P := by
    refine ⟨⊤, fun V _ => ?_⟩
    have : IsIso (⊤ : Subobject B').arrow.hom :=
      inferInstanceAs (IsIso ((isQuasicoherentDModule X).ι.map (⊤ : Subobject B').arrow))
    refine fun s => ⟨(inv (⊤ : Subobject B').arrow.hom).val.app (op V) s, ?_⟩
    exact congrArg (fun f : B ⟶ B => f.val.app (op V) s)
      (IsIso.inv_hom_id (⊤ : Subobject B').arrow.hom)
  obtain ⟨P, hP, hmin⟩ :=
    (wellFounded_lt (α := Subobject B')).has_min {P | p P} htop
  let ι := P.arrow.hom
  have : Mono ι := inferInstanceAs (Mono ((isQuasicoherentDModule X).ι.map P.arrow))
  refine ⟨(P : DModule X).obj, ι, inferInstance, hB.of_mono ι (P : DModule X).property,
    fun V hV => ⟨app_injective_of_mono ι V, hP V hV⟩, fun N hN hW g => ?_⟩
  let K : DModule X := ⟨kernel g, isQuasicoherentDModule_kernel g (P : DModule X).property hN⟩
  let κ : K ⟶ (P : DModule X) := ObjectProperty.homMk (kernel.ι g)
  have : Mono κ.hom := inferInstanceAs (Mono (kernel.ι g))
  have : Mono κ := (isQuasicoherentDModule X).ι.mono_of_mono_map this
  have : Mono (κ ≫ P.arrow) := mono_comp _ _
  have hle : Subobject.mk (κ ≫ P.arrow) ≤ P := Subobject.mk_le_of_comm κ rfl
  have hQ : p (Subobject.mk (κ ≫ P.arrow)) := fun V hV s => by
    obtain ⟨m, rfl⟩ := hP V hV s
    obtain ⟨t, rfl⟩ := exists_kernel_app_eq g V (s := m) ((hW V hV).elim _ _)
    refine ⟨(Subobject.underlyingIso (κ ≫ P.arrow)).inv.hom.val.app (op V) t, ?_⟩
    exact congrArg (fun f : K ⟶ B' => f.hom.val.app (op V) t)
      (Subobject.underlyingIso_arrow (κ ≫ P.arrow))
  have heq : Subobject.mk (κ ≫ P.arrow) = P := hle.eq_of_not_lt (hmin _ hQ)
  have : IsIso κ := by
    have h : (Subobject.underlyingIso (κ ≫ P.arrow)).inv ≫ (Subobject.isoOfEq _ _ heq).hom = κ := by
      rw [← cancel_mono P.arrow]
      simp
    rw [← h]
    infer_instance
  have : IsIso (kernel.ι g) :=
    inferInstanceAs (IsIso ((isQuasicoherentDModule X).ι.map κ))
  rw [← cancel_epi (kernel.ι g), kernel.condition, comp_zero]

/-- A holonomic module vanishing off the closure of a locally closed `Y`, without sections
supported on the boundary and with the local form of the direct image of `O_Y`, contains the
intermediate extension of `O_Y`. -/
theorem exists_isIntermediateExtensionOfStructure_of_holonomic {Y : Set X.left}
    (hY : IsLocallyClosed Y) {B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hB : IsHolonomicDModule B)
    (hzero : IsZeroOn B ⟨(closure Y)ᶜ, isClosed_closure.isOpen_compl⟩)
    (hinj : ∀ V : X.left.Opens, Function.Injective (B.val.map (homOfLE
      (inf_le_left : V ⊓ ⟨coborder Y, hY.isOpen_coborder⟩ ≤ V)).op))
    (hlocal : ∀ x ∈ Y, ∃ (V : X.left.Opens) (hV : IsAffineOpen V) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (S : Set (Fin n)),
      x ∈ V ∧ (∀ y ∈ V, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) ∧
        Nonempty ((differentialOperatorsOn X V ⧸ deltaRelations hV c S)
          ≃ₗ[differentialOperatorsOn X V] dSections B V)) :
    ∃ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (ι : M ⟶ B), Mono ι ∧
      (∀ V ≤ (⟨coborder Y, hY.isOpen_coborder⟩ : X.left.Opens),
        Function.Bijective (ι.val.app (op V))) ∧
      IsIntermediateExtensionOfStructure X Y M := by
  set W : X.left.Opens := ⟨coborder Y, hY.isOpen_coborder⟩
  obtain ⟨M, ι, hι, hM, hiso, hquot⟩ := exists_minimal_subobject hB W
  have hbd : IsClosed (closure Y \ Y) := isOpen_compl_iff.1 hY.isOpen_coborder
  have hcompl : (⟨(closure (closure Y \ Y))ᶜ, isClosed_closure.isOpen_compl⟩ : X.left.Opens) = W :=
    Opens.ext (by simp [W, coborder])
  refine ⟨M, ι, hι, hiso, hM, fun V hV => ?_, fun N hN hNW => ?_, fun x hx => ?_⟩
  · have := hzero V hV
    exact (app_injective_of_mono ι V).subsingleton
  · rw [hcompl] at hNW
    refine ⟨fun f => ?_, hquot N hN hNW⟩
    refine (cancel_mono ι).1 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ?_))
    ext s
    refine hinj V.unop ?_
    rw [← PresheafOfModules.naturality_apply, (hNW _ inf_le_right).elim
      (N.val.map (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op s) 0, map_zero]
    rw [Limits.zero_comp]
    exact (map_zero (B.val.map (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op).hom).symm
  · obtain ⟨V, hV, n, c, S, hxV, hS, ⟨e⟩⟩ := hlocal x hx
    have hVW : V ≤ W := fun y hy h => h.2 ((hS y hy).2 fun i hi hyi => by
      obtain ⟨z, hz, hzY⟩ := mem_closure_iff.1 h.1
        (X.left.basicOpen (c.coord i) : Set X.left) (X.left.basicOpen _).isOpen hyi
      exact (hS z (X.left.basicOpen_le _ hz)).1 hzY i hi hz)
    exact ⟨V, hV, n, c, S, hxV, hS,
      ⟨e.trans (LinearEquiv.ofBijective (dSectionsMap ι V) (hiso V hVW)).symm⟩⟩

end ClassicalLanglands
