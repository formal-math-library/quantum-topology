/-
Transfers of an extension whose kernel has homology in degree two at most.
-/
import Canon.Lemmas.StableMappingClass.GroupHomology.InducedBarHomology
import Canon.Lemmas.StableMappingClass.GroupHomology.ShiftedLift

/-!
# Transfers along an extension

Let `p : E →* G` be onto and let the homology of the kernel vanish above degree two.  For every
two-chain of the induced bar complex that differs from its translates by boundaries there is a map
of complexes from the bar complex of `G` to the induced bar complex, two degrees up, that starts at
this chain (`StableMappingClass.exists_transfer_of_translate`), and two such maps that agree in
degree zero up to a boundary are homotopic (`StableMappingClass.exists_transfer_homotopy`).
-/

universe u

open CategoryTheory Finsupp Rep

noncomputable section

namespace StableMappingClass

variable (k : Type u) [CommRing k] {E G : Type u} [Group E] [Group G] (p : E →* G)

/-- The differential of the chains of a group in a displayed degree. -/
theorem inhomogeneousChains_d_eq {H : Type u} [Group H] (n : ℕ)
    (v : (Fin (n + 1) → H) →₀ k) :
    (groupHomology.inhomogeneousChains (Rep.trivial k H k)).d (n + 1) n v =
      groupHomology.inhomogeneousChains.d (Rep.trivial k H k) n v :=
  ConcreteCategory.congr_hom
    (groupHomology.inhomogeneousChains.d_def (A := Rep.trivial k H k) n) v

/-- The differential of the underlying complex of the induced bar complex. -/
theorem inducedBarModules_d (n : ℕ) (c : (Fin (n + 1) → E) →₀ MonoidAlgebra k G) :
    (inducedBarModules k p).d (n + 1) n c = (inducedBarD k p n).hom c := by
  change ((inducedBar k p).d (n + 1) n).hom c = _
  rw [inducedBar_d]

/-- Where the homology of the kernel vanishes every cycle of the induced complex is a boundary. -/
theorem exists_inducedBarD_eq (hp : Function.Surjective p) (i : ℕ)
    (h : Limits.IsZero (groupHomology (Rep.trivial k p.ker k) (i + 1)))
    {c : (Fin (i + 1) → E) →₀ MonoidAlgebra k G} (hc : (inducedBarD k p i).hom c = 0) :
    ∃ b, (inducedBarD k p (i + 1)).hom b = c := by
  obtain ⟨z, hz, b, hb⟩ := exists_cycle_lift (kernelToInducedBar k p) i
    (isIso_homologyMap_kernelToInducedBar k p hp (i + 1)) ((inducedBarModules_d k p i c).trans hc)
  obtain ⟨z', rfl⟩ := exists_iCycles_eq i hz
  have := ModuleCat.subsingleton_of_isZero h
  obtain ⟨a, ha⟩ := (homologyπ_eq_zero_iff_exists_d (i + 1) z').1 (Subsingleton.elim (α :=
    groupHomology (Rep.trivial k p.ker k) (i + 1)) _ _)
  let b' : (Fin (i + 2) → E) →₀ MonoidAlgebra k G := b
  refine ⟨b' + kernelToInducedBarF k p (i + 2) a, ?_⟩
  rw [map_add]
  have h1 : (inducedBarD k p (i + 1)).hom b' =
      c - kernelToInducedBarF k p (i + 1) ((groupHomology.inhomogeneousChains
        (Rep.trivial k p.ker k)).iCycles (i + 1) z') :=
    (inducedBarModules_d k p (i + 1) b').symm.trans hb
  have h2 : (inducedBarD k p (i + 1)).hom (kernelToInducedBarF k p (i + 2) a) =
      kernelToInducedBarF k p (i + 1) ((groupHomology.inhomogeneousChains
        (Rep.trivial k p.ker k)).iCycles (i + 1) z') :=
    (kernelToInducedBarF_comm k p (i + 1) a).trans
      (congrArg _ ((inhomogeneousChains_d_eq k (i + 1) a).symm.trans ha))
  rw [h1, h2, sub_add_cancel]

/-- The induced complex is exact where the homology of the kernel vanishes. -/
theorem exact_inducedBarD (hp : Function.Surjective p) (i : ℕ)
    (h : Limits.IsZero (groupHomology (Rep.trivial k p.ker k) (i + 1))) :
    (ShortComplex.mk _ _ (inducedBarD_comp k p i)).Exact := by
  apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff]
  exact fun c hc => exists_inducedBarD_eq k p hp i h hc

/-- The translate of a chain of the induced complex. -/
def translateChain (n : ℕ) (γ : G) :
    ((Fin n → E) →₀ MonoidAlgebra k G) →ₗ[k] ((Fin n → E) →₀ MonoidAlgebra k G) :=
  (Rep.free k G (Fin n → E)).ρ γ

/-- A generator of the free representation. -/
abbrev gen {α : Type u} (x : α) : α →₀ MonoidAlgebra k G := single x (.single 1 1)

/-- A constant start whose translates differ from it by boundaries extends to degree one. -/
theorem exists_transfer_step (c : (Fin 2 → E) →₀ MonoidAlgebra k G)
    (hb : ∀ g : G, ∃ b, (inducedBarD k p 2).hom b = translateChain k 2 g c - c) :
    ∃ ψ : Rep.free k G (Fin 1 → G) ⟶ Rep.free k G (Fin 3 → E),
      ψ ≫ inducedBarD k p 2 = barComplex.d k G 0 ≫
        (Rep.freeLift k G _ (fun _ : Fin 0 → G => c) :
          Rep.free k G (Fin 0 → G) ⟶ Rep.free k G (Fin 2 → E)) := by
  choose b hb using hb
  refine ⟨Rep.freeLift k G _ fun g => b (g 0), free_ext k G _ _ _ fun g => ?_⟩
  refine (congrArg (inducedBarD k p 2).hom (Representation.freeLift_single_single
    (Representation.free k G (Fin 3 → E)) g 1 1 fun g => b (g 0))).trans ?_
  rw [map_one, one_smul]
  refine (hb (g 0)).trans ?_
  have hφ : ∀ x γ (r : k), (Representation.freeLift (Representation.free k G (Fin 2 → E))
      fun _ : Fin 0 → G => c) (single x (.single γ r)) = r • translateChain k 2 γ c :=
    fun x γ r => Representation.freeLift_single_single _ x γ r _
  refine Eq.trans ?_ (congrArg (Representation.freeLift (Representation.free k G (Fin 2 → E))
    fun _ : Fin 0 → G => c) (barComplex.d_single (k := k) 0 g)).symm
  rw [map_add, map_sum, hφ]
  simp [hφ, translateChain, sub_eq_add_neg]

variable {k p} (hp : Function.Surjective p)
  (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
include hp hvan

/-- **A transfer starts at every invariant cycle**: a two-chain of the induced complex that
differs from its translates by boundaries starts a map of complexes two degrees up. -/
theorem exists_transfer_of_translate {c : (Fin 2 → E) →₀ MonoidAlgebra k G}
    (hb : ∀ g : G, ∃ b, (inducedBarD k p 2).hom b = translateChain k 2 g c - c) :
    ∃ f : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → E),
      (∀ x, (f 0).hom (gen k x) = c) ∧
        ∀ n, f (n + 1) ≫ inducedBarD k p (n + 2) = barComplex.d k G n ≫ f n := by
  let φ : Rep.free k G (Fin 0 → G) ⟶ Rep.free k G (Fin 2 → E) := Rep.freeLift k G _ fun _ => c
  have hψ := exists_transfer_step k p c hb
  obtain ⟨f, hf0, hf⟩ := exists_shiftedLift (P := fun n => Rep.free k G (Fin n → G))
    (C := fun n => Rep.free k G (Fin (n + 2) → E)) (fun n => barComplex.d k G n)
    (fun n => inducedBarD k p (n + 2))
    (fun n => by
      rw [← barComplex.d_def, ← barComplex.d_def]
      exact (barComplex k G).d_comp_d _ _ _)
    (fun n => inducedBarD_comp k p (n + 2))
    (fun n => exact_inducedBarD k p hp (n + 2) (hvan (n + 2 + 1) (by omega))) φ hψ
  refine ⟨f, fun x => ?_, hf⟩
  rw [hf0]
  refine (Representation.freeLift_single_single (Representation.free k G (Fin 2 → E)) x 1 1
    fun _ => c).trans ?_
  simp

/-- **Transfers are unique up to homotopy** given their value in degree zero up to a boundary. -/
theorem exists_transfer_homotopy
    {f f' : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → E)}
    (hf : ∀ n, f (n + 1) ≫ inducedBarD k p (n + 2) = barComplex.d k G n ≫ f n)
    (hf' : ∀ n, f' (n + 1) ≫ inducedBarD k p (n + 2) = barComplex.d k G n ≫ f' n)
    (h₀ : ∀ x, ∃ b, (inducedBarD k p 2).hom b = (f 0).hom (gen k x) - (f' 0).hom (gen k x)) :
    ∃ h : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 3) → E),
      f 0 - f' 0 = h 0 ≫ inducedBarD k p 2 ∧
        ∀ n, f (n + 1) - f' (n + 1) =
          h (n + 1) ≫ inducedBarD k p (n + 3) + barComplex.d k G n ≫ h n := by
  choose b hb using h₀
  exact exists_shiftedLift_homotopy (P := fun n => Rep.free k G (Fin n → G))
    (C := fun n => Rep.free k G (Fin (n + 2) → E)) (fun n => barComplex.d k G n)
    (fun n => inducedBarD k p (n + 2))
    (fun n => by
      rw [← barComplex.d_def, ← barComplex.d_def]
      exact (barComplex k G).d_comp_d _ _ _)
    (fun n => inducedBarD_comp k p (n + 2))
    (fun n => exact_inducedBarD k p hp (n + 2) (hvan (n + 2 + 1) (by omega))) f f' hf hf'
    ⟨Rep.freeLift k G _ b, free_ext k G _ _ _ fun x => by
      refine (congrArg (inducedBarD k p 2).hom (Representation.freeLift_single_single
        (Rep.free k G (Fin 3 → E)).ρ x 1 1 b)).trans ?_
      rw [map_one, one_smul]
      exact (hb x).trans rfl⟩

end StableMappingClass
