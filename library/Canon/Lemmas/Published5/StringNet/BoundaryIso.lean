import Canon.Lemmas.Published5.StringNet.BoundaryClass
import Canon.Lemmas.Published5.StringNet.InsertionNear
import Canon.Lemmas.Published5.StringNet.LegTransport
import Canon.Lemmas.Published5.StringNet.StraightStrands

/-!
# String nets with objects on the boundary and isomorphisms of surfaces

An isomorphism of surfaces that carries the parametrised boundary circles of the first one to those
of the second one gives an isomorphism of the string-net spaces with the same objects on the
boundary.

## Main definitions

* `Published5.StringNet.IsCollarIso`: such an isomorphism of surfaces.

## Main results

* `Published5.StringNet.IsCollarIso.nonempty_boundarySpace_equiv`: the isomorphism of the spaces.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s t v u

namespace Published5.StringNet

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : SurfaceOrientation S}
  {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T] {τ : SurfaceOrientation T} {A : Type}

/-- An isomorphism of oriented surfaces that carries the collars of the first one to those of the
second one. -/
structure IsCollarIso (c : Collars σ A) (c' : Collars τ A) (φ : S → T) : Prop where
  isSurfaceEmbedding : IsSurfaceEmbedding σ τ φ
  surjective : Surjective φ
  map : ∀ a x, φ (c.map a x) = c'.map a x

namespace IsCollarIso

variable {c : Collars σ A} {c' : Collars τ A} {φ : S → T} (hφ : IsCollarIso c c' φ)
include hφ

theorem map_eq_iff {a : A} {x : Cylinder} {y : S} : c'.map a x = φ y ↔ c.map a x = y := by
  rw [← hφ.map, hφ.isSurfaceEmbedding.injective.eq_iff]

theorem image_interior : φ '' c.interior = c'.interior := by
  rw [Collars.interior, image_compl_eq ⟨hφ.isSurfaceEmbedding.injective, hφ.surjective⟩,
    image_iUnion, Collars.interior]
  simp_rw [← image_comp]
  exact congrArg compl (iUnion_congr fun a => image_congr fun x _ => hφ.map a x)

theorem shift (f : ℝ ≃o ℝ) (x : S) : φ (c.shift f x) = c'.shift f (φ x) := by
  rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
  · rw [c.shift_map, hφ.map, hφ.map, c'.shift_map]
  · rw [c.shift_of_forall _ h, c'.shift_of_forall _ fun a ⟨y, hy⟩ => h a ⟨y, hφ.map_eq_iff.1 hy⟩]

section Insertion

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [Fintype A] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] {V W : A → CircleValue C}

/-- **The isomorphism carries insertions to insertions.** -/
theorem insertion_agreeOutside {Γ : GraphWithLegs σ c.interior (c.value V)}
    {Γ' : GraphWithLegs τ c'.interior (c'.value V)}
    (h : Γ'.toGraphData = mapData φ Γ.toGraphData) (F : ∀ a, AnnulusGraph (V a) (W a)) :
    (collarInsertion Γ' F).AgreeOutside (mapData φ (collarInsertion Γ F).toGraphData) ∅ := by
  have hi := hφ.isSurfaceEmbedding.injective
  refine agreeOutside_of_near (collarInsertion Γ' F).toColouredGraph
    (imageGraph hφ.isSurfaceEmbedding (mapsTo_univ _ univ) (collarInsertion Γ F).toColouredGraph)
    (F := ⋃ a, (fun p : ℝ × C => c'.map a (proj ⟨p.1, 1 / 2⟩)) '' {p | p ∈ (V a).points})
    (finite_iUnion fun a => (List.finite_toSet _).image _) (fun x hx => ?_) (fun x hx => ?_)
    fun x hx => ?_
  · obtain ⟨a, p, -, rfl⟩ := mem_iUnion.1 hx
    exact c'.insertion_vertex_ne Γ' F rfl
  · obtain ⟨a, p, -, rfl⟩ := mem_iUnion.1 hx
    rintro ⟨v, hv⟩
    exact c.insertion_vertex_ne Γ F rfl ⟨v, (hφ.map_eq_iff.1 hv.symm).symm⟩
  obtain ⟨x, rfl⟩ := hφ.surjective x
  by_cases hx' : ∃ a y, c.map a y = x ∧ y.2 ≤ 1 / 2
  · obtain ⟨a, y, rfl, hy⟩ := hx'
    rw [hφ.map] at hx ⊢
    rcases hy.lt_or_eq with hy | hy
    · refine (c'.insertion_near_collar Γ' F hy).trans (AgreeNear.symm ?_)
      have h1 := (c.insertion_near_collar (a := a) Γ F hy).image hφ.isSurfaceEmbedding.isOpenMap hi
      rwa [hφ.map, show mapData φ (mapData (c.map a) (lowerGraph (F a)).toGraphData) =
        mapData (c'.map a) (lowerGraph (F a)).toGraphData from
          congrArg (fun ψ => mapData ψ _) (funext (hφ.map a) : φ ∘ c.map a = c'.map a)] at h1
    · refine agreeNear_of_notMem _ _ (fun hm => ?_) fun hm => ?_
      · obtain ⟨p, hp, rfl⟩ := c'.exists_of_mem_insertion Γ' F hm hy
        exact hx (mem_iUnion.2 ⟨a, p, hp, rfl⟩)
      · obtain ⟨z, hz, e⟩ := support_mapData φ (collarInsertion Γ F).toGraphData ▸ hm
        obtain rfl := hφ.map_eq_iff.1 e.symm
        obtain ⟨p, hp, rfl⟩ := c.exists_of_mem_insertion Γ F hz hy
        exact hx (mem_iUnion.2 ⟨a, p, hp, rfl⟩)
  · push Not at hx'
    refine (c'.insertion_near_pushed Γ' F fun a y h => hx' a y (hφ.map_eq_iff.1 h)).trans
      (AgreeNear.symm ?_)
    rw [show (c'.pushedGraph Γ').toGraphData = mapData φ (c.pushedGraph Γ).toGraphData from
      (congrArg (mapData (c'.shift squeezeUp)) h).trans (congrArg (fun ψ => mapData ψ Γ.toGraphData)
        (funext fun x => (hφ.shift squeezeUp x).symm : c'.shift squeezeUp ∘ φ =
          φ ∘ c.shift squeezeUp))]
    exact (c.insertion_near_pushed Γ F hx').image hφ.isSurfaceEmbedding.isOpenMap hi

/-- **The string nets with a boundary value** of the two surfaces. -/
theorem exists_equiv [Nonempty S] (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]
    (V : A → CircleValue C) :
    ∃ e : SpaceWithLegs k σ c.interior (c.value V) ≃ₗ[k] SpaceWithLegs k τ c'.interior (c'.value V),
      ∀ Γ, ∃ Γ', Γ'.toGraphData = mapData φ Γ.toGraphData ∧
        e (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ' := by
  have hne : c'.interior.Nonempty := by
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · exact ⟨φ (Classical.arbitrary S), fun hx => (mem_iUnion.1 hx).elim fun a _ => isEmptyElim a⟩
    · exact ⟨c'.map a (proj ⟨0, 1⟩), (c'.map_mem_interior a _).2 one_pos⟩
  refine exists_imageEquiv (V := c.value V) (V' := c'.value V) k hφ.isSurfaceEmbedding
    (R := Homeomorph.refl T) .refl hφ.image_interior hne isCompact_empty (empty_subset _) ?_
  have e : (c.legs V).map (fun p => (φ ∘ p.1, p.2)) = c'.legs V := by
    rw [Collars.legs, List.map_flatMap]
    refine List.flatMap_congr fun a _ => ?_
    rw [List.map_map]
    exact List.map_congr_left fun p _ => Prod.ext (funext fun t => hφ.map a _) rfl
  rw [show mapData (Homeomorph.refl T ∘ φ) (strands (c.value V).1) = strands (c'.value V).1 from
    (mapData_strands φ (c.legs V)).trans (congrArg strands e)]
  exact ⟨strands_occursOutside_of_subset (List.Subset.refl _) _,
    strands_occursOutside_of_subset (List.Subset.refl _) _⟩

end Insertion

end IsCollarIso

section BoundarySpace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] {c : Collars σ A} {c' : Collars τ A}
  (Y : Karoubi (Mat_ (CirclesCat k C A)))

/-- Maps between the string nets with boundary values that commute with the action of the string
nets on the boundary give a map for every object on the boundary. -/
theorem BoundarySpace.exists_map (e : ∀ V : A → CircleValue C,
      SpaceWithLegs k σ c.interior (c.value V) →ₗ[k] SpaceWithLegs k τ c'.interior (c'.value V))
    (he : ∀ V W (f : CirclesCat.obj k V ⟶ CirclesCat.obj k W) z,
      e W (c.act k f z) = c'.act k f (e V z)) :
    ∃ f : BoundarySpace k c Y →ₗ[k] BoundarySpace k c' Y,
      ∀ V φ z, f (pair k V φ z) = pair k V φ (e V z) := by
  have h V W (φ : BoundaryHom k Y W) (F : ∀ a, AnnulusGraph (V a) (W a))
      (Γ : GraphWithLegs σ c.interior (c.value V)) : (pair k V).compl₂ (e V)
        ((circlesEmbedding k C A).map (CirclesCat.homMk k F) ≫ φ) (SpaceWithLegs.mk k Γ) =
          (pair k W).compl₂ (e W) φ (SpaceWithLegs.mk k (collarInsertion Γ F)) := by
    rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply, ← c.act_homMk k, he, pair_act]
  refine ⟨lift k _ h, fun V φ z => LinearMap.congr_fun (f := lift k _ h ∘ₗ pair k V φ)
    (g := pair k V φ ∘ₗ e V) (SpaceWithLegs.hom_ext fun Γ => ?_) z⟩
  rw [LinearMap.comp_apply, pair_mk, lift_mk]
  rfl

/-- **The string nets with an object on the boundary** of isomorphic surfaces. -/
theorem IsCollarIso.nonempty_boundarySpace_equiv [Nonempty S] {φ : S → T}
    (hφ : IsCollarIso c c' φ) : Nonempty (BoundarySpace k c Y ≃ₗ[k] BoundarySpace k c' Y) := by
  choose e g hg hge using hφ.exists_equiv (C := C) k
  have he V W (f : CirclesCat.obj k V ⟶ CirclesCat.obj k W) z :
      e W (c.act k f z) = c'.act k f (e V z) := by
    refine LinearMap.congr_fun (LinearMap.congr_fun
      (f := LinearMap.llcomp k _ _ _ (e W).toLinearMap ∘ₗ c.act k)
      (g := LinearMap.lcomp k _ (e V).toLinearMap ∘ₗ c'.act k)
      (LinearMap.ext_on_range (span_homMk k) fun F => SpaceWithLegs.hom_ext fun Γ => ?_) f) z
    refine (congrArg (e W) (c.act_homMk k F Γ)).trans ((hge W _).trans (Eq.trans ?_
      (congrArg (c'.act k (CirclesCat.homMk k F)) (hge V Γ)).symm))
    rw [c'.act_homMk k]
    exact (c'.mk_eq_of_agreeOutside k
      (hg W (collarInsertion Γ F) ▸ hφ.insertion_agreeOutside (hg V Γ) F)).symm
  obtain ⟨f, hf⟩ := BoundarySpace.exists_map k Y (fun V => (e V).toLinearMap) he
  obtain ⟨f', hf'⟩ := BoundarySpace.exists_map k Y (fun V => (e V).symm.toLinearMap)
    fun V W f z => (e W).symm_apply_eq.2 (by
      rw [he]
      exact congrArg _ ((e V).apply_symm_apply z).symm)
  exact ⟨.ofLinearMap f f'
    (BoundarySpace.hom_ext k fun ⟨V, φ, Γ⟩ => by
      rw [LinearMap.comp_apply, ← BoundarySpace.pair_mk, hf', hf]
      exact congrArg _ ((e V).apply_symm_apply _))
    (BoundarySpace.hom_ext k fun ⟨V, φ, Γ⟩ => by
      rw [LinearMap.comp_apply, ← BoundarySpace.pair_mk, hf, hf']
      exact congrArg _ ((e V).symm_apply_apply _))⟩

end BoundarySpace

end Published5.StringNet
