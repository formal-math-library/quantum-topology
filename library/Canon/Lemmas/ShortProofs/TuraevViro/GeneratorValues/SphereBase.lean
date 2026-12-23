/-
The sphere with one loop has a sphere value.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereValue
import Canon.Lemmas.StringNet.PlaquetteAlgebra
import Canon.Lemmas.StringNet.SphereSpace
import Canon.StringNet.SphereEvaluation

/-!
# The sphere value of the loop on the sphere

On a surface without discs the nets of the extended surface are those of the surface.  On the
sphere with one vertex and one loop they are the multiples of the empty graph, and a loop around
the vertex is the dimension of its colour.

## Main definitions

* `forgetNet`: the comparison of the two spaces.

## Main results

* `hasSphereValue_loopSphere`: the sphere value.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat CombinatorialMapB

namespace ShortProofs.TuraevViroExtended

section Forget

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- A net of an extended surface without discs as a net of the surface. -/
noncomputable def forgetMap :
    extendedSpace k C M o base (fun _ => none) →ₗ[k] space k C M o base :=
  extendedLift (fun X ψ => mk k M o base X ψ)
    (fun _ _ _ _ f h hf => mk_add f h hf)
    (fun _ _ _ f c h hf => mk_smul f c h hf)
    (fun _ _ g ψ => mk_slide g ψ)

/-- A net of the surface as a net of the extended surface without discs. -/
noncomputable def rememberMap :
    space k C M o base →ₗ[k] extendedSpace k C M o base (fun _ => none) :=
  lift (fun X ψ => extendedMk k M o base (fun _ => none) X ψ)
    (fun _ _ _ _ f h hf => extendedMk_add (Y := fun _ => none) f h hf)
    (fun _ _ _ f c h hf => extendedMk_smul (Y := fun _ => none) f c h hf)
    (fun _ _ g ψ => extendedMk_slide (Y := fun _ => none) g ψ)

theorem forgetMap_mk (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    forgetMap (extendedMk k M o base (fun _ => none) X ψ) = mk k M o base X ψ := by
  unfold forgetMap
  exact extendedLift_mk (Y := fun _ => none) _ _ _ _ X ψ

theorem rememberMap_mk (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    rememberMap (mk k M o base X ψ) = extendedMk k M o base (fun _ => none) X ψ := by
  unfold rememberMap
  exact lift_mk _ _ _ _ X ψ

/-- The nets of an extended surface without discs as nets of the surface. -/
noncomputable def forgetNet :
    extendedSpace k C M o base (fun _ => none) ≃ₗ[k] space k C M o base :=
  LinearEquiv.ofLinearMap forgetMap rememberMap
    (hom_ext fun X ψ => (congrArg forgetMap (rememberMap_mk X ψ)).trans (forgetMap_mk X ψ))
    (extendedHom_ext fun X ψ => (congrArg rememberMap (forgetMap_mk X ψ)).trans
      (rememberMap_mk X ψ))

theorem forgetNet_mk (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    forgetNet (extendedMk k M o base (fun _ => none) X ψ) = mk k M o base X ψ :=
  forgetMap_mk X ψ

/-- The empty graph is the empty graph. -/
theorem forgetNet_plainNet : forgetNet (plainNet k (C := C) M o base) = emptyNet k M o base :=
  forgetNet_mk _ _

/-- The loops are the loops. -/
theorem forgetNet_extendedLoops (a : V → C) (x : extendedSpace k C M o base fun _ => none) :
    forgetNet (extendedLoops k M o base (fun _ => none) a x) =
      loops k M o base a (forgetNet x) := by
  refine LinearMap.congr_fun (f := forgetNet.toLinearMap ∘ₗ extendedLoops k M o base _ a)
    (g := loops k M o base a ∘ₗ forgetNet.toLinearMap) (extendedHom_ext fun X ψ => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedLoops_mk]
  refine (forgetNet_mk _ _).trans (Eq.trans ?_ (congrArg _ (forgetNet_mk X ψ)).symm)
  exact (loops_mk k M o base a ⟨X, ψ⟩).symm

end Forget

/-- **The sphere with one loop has a sphere value.** -/
theorem hasSphereValue_loopSphere {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] :
    HasSphereValue k C loopSphere loopSphereOrientation id := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  set g₀ := forgetNet (plainNet k (C := C) loopSphere loopSphereOrientation id) with hg₀
  have hne : g₀ ≠ 0 := by
    rw [hg₀, forgetNet_plainNet]
    exact (show IsTrivialNet k loopSphere loopSphereOrientation id _ from
      ⟨fun _ => 𝟙_ C, fun f => (unitWordIso _ (walk loopSphere (id f))).inv, 1,
        fun _ => ⟨Iso.refl _⟩, fun f h => by
          have := IsFusion.simple_unit k C
          have h' := congrArg (· ≫ (unitWordIso (C := C) loopSphereOrientation.1
            (walk loopSphere (id f))).hom) h
          simp only [Iso.inv_hom_id, Limits.zero_comp] at h'
          exact id_nonzero (𝟙_ C) h', one_ne_zero, (one_smul k _).symm⟩).ne_zero k (by decide)
  let g := mkLoopSphere k (𝟙_ C) (pairVertex (𝟙 (𝟙_ C)) (unitDualIso C).inv)
  have hspan : ∀ y : space k C loopSphere loopSphereOrientation id, ∃ c : k, c • g = y := by
    intro y
    refine Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ (show y ∈ Submodule.span k
      (Set.range fun G : Graph C loopSphere loopSphereOrientation id =>
        mk k loopSphere loopSphereOrientation id G.1 G.2) from by rw [span_range_mk]; trivial))
    rintro _ ⟨G, rfl⟩
    obtain ⟨c, hc⟩ := exists_mk_eq_smul_mkLoopSphere k hunit G.1 G.2
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  have hspan₀ : ∀ y, ∃ c : k, c • g₀ = y := fun y => by
    obtain ⟨c₀, h₀⟩ := hspan g₀
    have hc₀ : c₀ ≠ 0 := fun h => hne (by rw [← h₀, h, zero_smul])
    obtain ⟨c, hc⟩ := hspan y
    exact ⟨c * c₀⁻¹, by rw [← h₀, smul_smul, inv_mul_cancel_right₀ hc₀, hc]⟩
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ g₀)
    ⟨fun a b h => smul_left_injective k hne h, hspan₀⟩
  let φ := e.symm.toLinearMap ∘ₗ (forgetNet (k := k) (C := C)).toLinearMap
  have hφ : φ (plainNet k loopSphere loopSphereOrientation id) = 1 :=
    e.symm_apply_eq.2 (one_smul k g₀).symm
  have hφg : ∀ x, forgetNet x = φ x • g₀ := fun x => (e.apply_symm_apply (forgetNet x)).symm
  refine ⟨φ, fun p X => LinearMap.ext fun x => ?_, hφ, fun ψ _ => LinearMap.ext fun x => ?_⟩
  · change e.symm (forgetNet (extendedLoops k _ _ _ _ _ x)) =
      PivotalCategoryB.scalarDim k X • e.symm (forgetNet x)
    rw [forgetNet_extendedLoops, loops_loopSphere k hunit, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul, loopAt_of_eq (Subsingleton.elim _ _) X]
  · have hx : x = φ x • plainNet k loopSphere loopSphereOrientation id :=
      forgetNet.injective (by rw [map_smul]; exact hφg x)
    conv_lhs => rw [hx]
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl

end ShortProofs.TuraevViroExtended
