import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Topology.Sheaves.Flasque

/-!
# Local preimages glue when the kernel is flasque

Let `g : F ⟶ G` be a map of sheaves of abelian groups such that every section of its kernel over
an open extends to the whole space. Then a section of `G` which locally is in the image of `g` is
the image of a section of `F`.

## Main results

* `TopCat.Sheaf.exists_app_eq_of_locally`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (g : F ⟶ G)

/-- A section which is locally an image is an image, if the sections killed by the map extend. -/
theorem exists_app_eq_of_locally
    (hker : ∀ (W : Opens X) (t : F.obj.obj (op W)), g.hom.app (op W) t = 0 →
      ∃ t' : F.obj.obj (op ⊤), g.hom.app (op ⊤) t' = 0 ∧
        F.obj.map (homOfLE (le_top : W ≤ ⊤)).op t' = t)
    {U : Opens X} (s : G.obj.obj (op U))
    (hs : ∀ x ∈ U, ∃ (W : Opens X) (hW : W ≤ U), x ∈ W ∧
      ∃ t : F.obj.obj (op W), g.hom.app (op W) t = G.obj.map (homOfLE hW).op s) :
    ∃ t : F.obj.obj (op U), g.hom.app (op U) t = s := by
  let K := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have hK : K.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g)
  have hinj (W : Opens X) : Function.Injective ((kernel.ι g).hom.app (op W)) := by
    intro a b hab
    have : Mono ((Sheaf.forget AddCommGrpCat.{u} X).map (kernel.ι g)) := Functor.map_mono _ _
    have hm : Mono (((evaluation _ _).obj (op W)).map
        ((Sheaf.forget AddCommGrpCat.{u} X).map (kernel.ι g))) := Functor.map_mono _ _
    exact (AddCommGrpCat.mono_iff_injective _).1 hm hab
  have : IsFlasque (kernel g) := ⟨fun {A B} i => (AddCommGrpCat.epi_iff_surjective _).2 fun z => by
    obtain ⟨t', ht', hres⟩ := hker B.unop ((kernel.ι g).hom.app B z)
      (congr(($(kernel.condition g)).hom.app B z))
    obtain ⟨z', hz'⟩ := sections_exact_of_left_exact (S := K) hK inferInstance t' ht'
    refine ⟨(kernel g).obj.map (homOfLE (le_top : A.unop ≤ ⊤)).op z', hinj B.unop ?_⟩
    rw [← Functor.map_comp_apply,
      show (homOfLE (le_top : A.unop ≤ ⊤)).op ≫ i = (homOfLE (le_top : B.unop ≤ ⊤)).op from
        Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
    exact ((kernel.ι g).hom.naturality_apply _ z').trans ((congrArg _ hz').trans hres)⟩
  let S := ShortComplex.mk (kernel.ι g) (Abelian.factorThruImage g)
    (by rw [← cancel_mono (Abelian.image.ι g), Category.assoc, Abelian.image.fac, kernel.condition,
      zero_comp])
  have hS : S.ShortExact :=
    { exact := by
        let φ : S ⟶ K := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := Abelian.image.ι g }
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hK
      mono_f := inferInstance
      epi_g := inferInstance }
  have hs0 : (cokernel.π g).hom.app (op U) s = 0 := by
    choose W hW hxW t ht using fun x : U => hs x x.2
    refine eq_of_locally_eq' (cokernel g) W U (fun x => homOfLE (hW x))
      (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) _ _ fun x => ?_
    rw [map_zero, ← (cokernel.π g).hom.naturality_apply, ← ht x]
    exact congr(($(cokernel.condition g)).hom.app (op (W x)) (t x))
  let I := ShortComplex.mk (Abelian.image.ι g) (cokernel.π g) (kernel.condition _)
  obtain ⟨s', hs'⟩ := sections_exact_of_left_exact (S := I)
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) inferInstance s hs0
  have : IsFlasque S.X₁ := ‹IsFlasque (kernel g)›
  obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective _).1 (IsFlasque.epi_of_shortExact hS) s'
  exact ⟨t, (congr(($(Abelian.image.fac g)).hom.app (op U) t)).symm.trans
    ((congrArg _ ht).trans hs')⟩

end TopCat.Sheaf
