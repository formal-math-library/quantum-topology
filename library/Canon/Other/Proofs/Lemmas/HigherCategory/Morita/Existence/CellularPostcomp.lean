import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularLevel
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CutPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtension

/-!
# Cellular maps into a sub-box

Composition with an inert map `g : k' ⟶ k` identifies the cellular maps into `k'` with the cellular
maps into `k` with values in its image; for an interval in one direction, those with values in it.

## Main results

* `Canon.MultiSimplex.mem_range_cellularPostcomp`
* `Canon.MultiSimplex.cellularPostcomp_comp`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon.MultiSimplex

variable {n : ℕ} {k k' k'' : MultiSimplex n}

variable {g : k' ⟶ k} (hg : IsInert g)

instance : (cellularPostcomp g hg).Faithful where
  map_injective e := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (congrArg (fun f ↦ f.hom.left) e :))

instance : (cellularPostcomp g hg).Full where
  map_surjective f := ⟨ObjectProperty.homMk (Over.homMk f.hom.left (hg.cancel
    ((Category.assoc _ _ _).trans (Over.w f.hom)))), rfl⟩

/-- Composition with an inert map is injective on objects. -/
theorem cellularPostcomp_obj_injective : Function.Injective (cellularPostcomp g hg).obj := by
  rintro ⟨⟨l, ⟨⟨⟩⟩, φ⟩, hφ⟩ ⟨⟨l', ⟨⟨⟩⟩, φ'⟩, hφ'⟩ e
  obtain rfl : l = l' := congrArg (fun ψ : CellularOver k ↦ ψ.obj.left) e
  have h : HEq (φ ≫ g) (φ' ≫ g) := congr_arg_heq (fun ψ : CellularOver k ↦ ψ.obj.hom) e
  obtain rfl : φ = φ' := hg.cancel (eq_of_heq h)
  rfl

/-- A cellular map with values in the image of an inert map factors through it. -/
theorem mem_range_cellularPostcomp (ψ : CellularOver k)
    (h : ∀ j t, ∃ s, (g j).toOrderHom s = (ψ.obj.hom j).toOrderHom t) :
    ψ ∈ Set.range (cellularPostcomp g hg).obj := by
  obtain ⟨⟨l, ⟨⟨⟩⟩, (φ : l ⟶ k)⟩, (hφ : IsCellular φ)⟩ := ψ
  choose s hs using h
  have hval : ∀ j t, ((φ j).toOrderHom t : ℕ) = (g j).toOrderHom 0 + (s j t : ℕ) := fun j t ↦
    (congrArg Fin.val (hs j t)).symm.trans (hg.apply_eq j (s j t))
  let u : l ⟶ k' := fun j ↦ SimplexCategory.Hom.mk ⟨s j, fun a b hab ↦ Fin.le_def.2 (by
    have := hval j a
    have := hval j b
    have := Fin.le_def.1 ((φ j).toOrderHom.monotone hab)
    omega)⟩
  have hu : IsCellular u := fun j t ↦ by
    have := hval j t.succ
    have := hval j t.castSucc
    have := hφ j t
    show (s j t.succ : ℕ) ≤ (s j t.castSucc : ℕ) + 1
    omega
  exact ⟨⟨Over.mk u, hu⟩, ObjectProperty.FullSubcategory.ext (congrArg Over.mk
    (funext fun j ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ hs j t))))⟩

/-- The values of a cellular map composed with an inert map are in its image. -/
theorem exists_eq_of_mem_range {ψ : CellularOver k} (h : ψ ∈ Set.range (cellularPostcomp g hg).obj)
    (j : Fin n) (t : Fin ((ψ.obj.left j).len + 1)) :
    ∃ s, (g j).toOrderHom s = (ψ.obj.hom j).toOrderHom t := by
  obtain ⟨χ, rfl⟩ := h
  exact ⟨(χ.obj.hom j).toOrderHom t, rfl⟩

/-- The image of composition with an inert map which is onto away from one direction. -/
theorem range_cellularPostcomp {i : Fin n} {J : Set (Fin ((k i).len + 1))}
    (hi : Set.range (g i).toOrderHom = J)
    (hne : ∀ j, j ≠ i → Function.Surjective (g j).toOrderHom) :
    Set.range (cellularPostcomp g hg).obj = {ψ | ValuesIn i J ψ} := by
  refine Set.ext fun ψ ↦ ⟨fun h t ↦ ?_, fun h ↦ mem_range_cellularPostcomp hg ψ fun j t ↦ ?_⟩
  · exact hi ▸ exists_eq_of_mem_range hg h i t
  · rcases eq_or_ne j i with rfl | hj
    · exact hi.symm.subset (h t)
    · exact hne j hj _

/-- Composition with a composite is composition with each. -/
theorem cellularPostcomp_comp {h : k'' ⟶ k'} (hh : IsInert h) :
    cellularPostcomp h hh ⋙ cellularPostcomp g hg =
      cellularPostcomp (h ≫ g) (hh.comp hg) := by
  have hleft : ∀ {ψ χ : CellularOver k} (e : ψ = χ),
      (eqToHom e).hom.left = eqToHom (congrArg (fun ψ ↦ ψ.obj.left) e) := by
    rintro ψ _ rfl
    rfl
  refine CategoryTheory.Functor.ext (fun ψ ↦ ?_) fun ψ χ f ↦
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  · obtain ⟨⟨l, ⟨⟨⟩⟩, (φ : l ⟶ k'')⟩, hφ⟩ := ψ
    show (⟨Over.mk ((φ ≫ h) ≫ g), _⟩ : CellularOver k) = ⟨Over.mk (φ ≫ h ≫ g), _⟩
    congr 2
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, hleft]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Equal inert maps compose alike. -/
theorem cellularPostcomp_congr {g g' : k' ⟶ k} (e : g = g') (hg : IsInert g) (hg' : IsInert g') :
    cellularPostcomp g hg = cellularPostcomp g' hg' := by
  subst e
  rfl

end Canon.MultiSimplex

namespace Canon

open MultiSimplex

variable {n : ℕ} {k k' : MultiSimplex n} {g : k' ⟶ k}

/-- A chain comes from at most one chain of cellular maps into the source of an inert map. -/
theorem chain_cellularPostcomp_injective (hg : IsInert g) {l : ℕ}
    {z z' : ComposableArrows (CellularOver k')ᵒᵖ l}
    (e : z ⋙ (cellularPostcomp g hg).op = z' ⋙ (cellularPostcomp g hg).op) : z = z' :=
  NerveSplit.eq_of_comp_faithful (fun j ↦ unop_injective
    (cellularPostcomp_obj_injective hg (congrArg unop (Functor.congr_obj e j)))) e

/-- The identity of the simplex index fixes the simplices. -/
theorem stdSimplex_map_id_app {b : SimplexCategory} {l : SimplexCategoryᵒᵖ}
    (θ : (SSet.stdSimplex.{0}.obj b).obj l) : (SSet.stdSimplex.map (𝟙 b)).app l θ = θ :=
  SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv θ))

/-- Composition with an inert map is injective on chains times a simplex. -/
theorem mono_nerveMap_cellularPostcomp (hg : IsInert g) (b : SimplexCategory) :
    Mono (nerveMap (cellularPostcomp g hg).op ⊗ₘ SSet.stdSimplex.{0}.map (𝟙 b)) := by
  have : ∀ l, Mono ((nerveMap (cellularPostcomp g hg).op ⊗ₘ
      SSet.stdSimplex.{0}.map (𝟙 b)).app l) := fun l ↦ (mono_iff_injective _).2 fun x y e ↦
    Prod.ext (chain_cellularPostcomp_injective hg (congrArg Prod.fst e))
      (((stdSimplex_map_id_app _).symm.trans (congrArg Prod.snd e)).trans
        (stdSimplex_map_id_app _))
  exact NatTrans.mono_of_mono_app _

/-- Successive restrictions of cellular levels are the restriction along the composite. -/
theorem cellularRestrict_comp {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k'' : MultiSimplex n}
    {b : SimplexCategory} (g : k' ⟶ k) (hg : IsInert g) (g' : k'' ⟶ k') (hg' : IsInert g')
    (h : k'' ⟶ k) (hh : IsInert h) (e : h = g' ≫ g) :
    cellularRestrict F g hg (𝟙 b) ≫ cellularRestrict F g' hg' (𝟙 b) =
      cellularRestrict F h hh (𝟙 b) := by
  subst e
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_
  refine NerveSection.ext (funext fun _ ↦ funext fun y ↦ eq_of_heq
    (NerveSection.app_congr_heq s.1 ?_))
  exact Prod.ext (Prod.ext (congrArg (fun G : CellularOver k'' ⥤ CellularOver k ↦
    (y.1.1 : ComposableArrows _ _) ⋙ G.op) (cellularPostcomp_comp hg hg'))
      (stdSimplex_map_id_app _)) rfl

end Canon
