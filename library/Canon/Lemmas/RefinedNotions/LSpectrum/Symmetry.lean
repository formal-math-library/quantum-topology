/-
The commutativity isomorphism of a smash product is a symmetry.
-/
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# The symmetry of a smash product

A smash product on the algebras over a monad on spectra is recorded with an isomorphism
`τ : M ∧ N ≅ N ∧ M` and one hexagon.  That `τ ∘ τ` is the identity, and the other hexagon, follow
from the rest of the structure: `τ ∘ τ` is the identity on `P ∧ P`, where it is the square of a
transposition of the factors of `P²`, and any two algebras `M` and `N` are quotients of one
algebra `P`, the free algebra on the product of their spectra.  So do the other laws of the unit
map `λ : S ∧ M → M`.

## Main statements

* `RefinedNotions.LSpectrum.braid_braid`: `τ ∘ τ = 1`.
* `RefinedNotions.LSpectrum.hexagon_reverse`: the second hexagon.
* `RefinedNotions.LSpectrum.assoc_unitMap`: the triangle for `M ∧ S ∧ N`.
* `RefinedNotions.LSpectrum.braid_unitMap`: `λ ∘ τ = λ` on `S ∧ S`, if `λ` is an isomorphism there.
-/

open CategoryTheory CoordinateFree

universe u v

noncomputable section

namespace RefinedNotions.LSpectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The product of two spectra, level by level. -/
def prod {A : IndexingSet U} (X Y : Spectrum.{u, v} A) : Spectrum.{u, v} A where
  obj :=
    { space V := X.obj.space V × Y.obj.space V
      base V := (X.obj.base V, Y.obj.base V)
      structureMap V W h :=
        ⟨fun p => (X.obj.structureMap V W h (p.1.1, p.2), Y.obj.structureMap V W h (p.1.2, p.2)),
          by fun_prop⟩
      structureMap_base V W h a :=
        Prod.ext (X.obj.structureMap_base V W h a) (Y.obj.structureMap_base V W h a)
      structureMap_infty V W h x :=
        Prod.ext (X.obj.structureMap_infty V W h x.1) (Y.obj.structureMap_infty V W h x.2)
      structureMap_self V x :=
        Prod.ext (X.obj.structureMap_self V x.1) (Y.obj.structureMap_self V x.2)
      structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b :=
        Prod.ext (X.obj.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x.1 a b)
          (Y.obj.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x.2 a b) }
  property V W h := by
    let e := (X.property V W h).homeomorph
    let e' := (Y.property V W h).homeomorph
    refine isHomeomorph_iff_exists_inverse.2
      ⟨(ContinuousMap.curry _).continuous.subtype_mk _, fun φ =>
        (e.symm ⟨(⟨Prod.fst, continuous_fst⟩ : C(X.obj.space W × Y.obj.space W, _)).comp φ.1,
            congrArg Prod.fst φ.2⟩,
          e'.symm ⟨(⟨Prod.snd, continuous_snd⟩ : C(X.obj.space W × Y.obj.space W, _)).comp φ.1,
            congrArg Prod.snd φ.2⟩), fun x => ?_, fun φ => ?_, ?_⟩
    · exact Prod.ext (e.symm_apply_apply x.1) (e'.symm_apply_apply x.2)
    · exact Subtype.ext <| ContinuousMap.ext fun a => Prod.ext
        (congrArg (fun ψ => ψ.1 a) (e.apply_symm_apply _))
        (congrArg (fun ψ => ψ.1 a) (e'.apply_symm_apply _))
    · exact (e.symm.continuous.comp (((ContinuousMap.continuous_postcomp _).comp
        continuous_subtype_val).subtype_mk _)).prodMk
        (e'.symm.continuous.comp (((ContinuousMap.continuous_postcomp _).comp
          continuous_subtype_val).subtype_mk _))

variable {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))}

/-- A map from a free algebra is an epimorphism if the map of spectra that determines it is one. -/
theorem epi_homEquiv_symm {X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)} {M : 𝕃.Algebra}
    (p : X ⟶ 𝕃.forget.obj M) [Epi p] : Epi ((𝕃.adj.homEquiv X M).symm p) :=
  ⟨fun f g h => 𝕃.forget.map_injective <| (cancel_epi p).1 <| by
    have h := congrArg (𝕃.adj.homEquiv X _) h
    rwa [𝕃.adj.homEquiv_naturality_right, 𝕃.adj.homEquiv_naturality_right,
      Equiv.apply_symm_apply] at h⟩

/-- Two algebras are quotients of one. -/
theorem exists_epi (M N : 𝕃.Algebra) :
    ∃ (P : 𝕃.Algebra) (p : P ⟶ M) (q : P ⟶ N), Epi p ∧ Epi q := by
  let p : prod M.A N.A ⟶ 𝕃.forget.obj M := ObjectProperty.homMk
    ⟨fun _ => ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun _ _ _ _ => rfl⟩
  let q : prod M.A N.A ⟶ 𝕃.forget.obj N := ObjectProperty.homMk
    ⟨fun _ => ⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ _ _ _ => rfl⟩
  let i : 𝕃.forget.obj M ⟶ prod M.A N.A := ObjectProperty.homMk
    ⟨fun V => ⟨fun x => (x, N.A.obj.base V), by fun_prop⟩, fun _ => rfl,
      fun V W h x => Prod.ext rfl (N.A.obj.structureMap_base V W h x.2).symm⟩
  let j : 𝕃.forget.obj N ⟶ prod M.A N.A := ObjectProperty.homMk
    ⟨fun V => ⟨fun x => (M.A.obj.base V, x), by fun_prop⟩, fun _ => rfl,
      fun V W h x => Prod.ext (M.A.obj.structureMap_base V W h x.2).symm rfl⟩
  have : IsSplitEpi p := ⟨⟨⟨i, rfl⟩⟩⟩
  have : IsSplitEpi q := ⟨⟨⟨j, rfl⟩⟩⟩
  exact ⟨𝕃.free.obj (prod M.A N.A), _, _, epi_homEquiv_symm p, epi_homEquiv_symm q⟩

variable (L : LSmashStructure 𝕃)

/-- On `P ∧ P`, the square of `τ` is the identity. -/
theorem braid_self (P : 𝕃.Algebra) : (L.braid P P).hom ≫ (L.braid P P).hom = 𝟙 _ := by
  have h := L.powerAct_swap_zero P
  have h' : (L.powerAct 2 (Equiv.swap 0 1)).app P ≫ (L.powerAct 2 (Equiv.swap 0 1)).app P =
      𝟙 _ := by
    rw [← NatTrans.comp_app, ← L.powerAct_mul, Equiv.swap_mul_self, L.powerAct_one, NatTrans.id_app]
  rw [← cancel_epi ((L.powerSucc 0 P).hom ≫ (L.smash.map (L.powerOne.hom.app P)).app P),
    ← Category.assoc, ← h, Category.assoc, ← h, reassoc_of% h']
  exact (Category.comp_id _).symm

/-- **`τ` is a symmetry**: `τ ∘ τ` is the identity of `M ∧ N`. -/
@[reassoc]
theorem braid_braid (M N : 𝕃.Algebra) : (L.braid M N).hom ≫ (L.braid N M).hom = 𝟙 _ := by
  obtain ⟨P, p, q, hp, hq⟩ := exists_epi M N
  have (Q : 𝕃.Algebra) : (L.smash.flip.obj Q).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (L.adj Q)
  have h₁ : Epi ((L.smash.map p).app P) := inferInstanceAs (Epi ((L.smash.flip.obj P).map p))
  have h₂ : Epi ((L.smash.map q).app M) := inferInstanceAs (Epi ((L.smash.flip.obj M).map q))
  have h₃ : Epi ((L.smash.obj M).map q) := by
    rw [← Category.comp_id ((L.smash.obj M).map q), ← (L.braid M N).hom_inv_id,
      reassoc_of% L.braid_naturality_right]
    infer_instance
  rw [← cancel_epi ((L.smash.map p).app P ≫ (L.smash.obj M).map q)]
  simp only [Category.assoc]
  rw [reassoc_of% L.braid_naturality_right, L.braid_naturality_left,
    reassoc_of% L.braid_naturality_left, reassoc_of% L.braid_naturality_right,
    reassoc_of% braid_self, Category.comp_id]

/-- The second hexagon, for `M ∧ (N ∧ P) ≅ P ∧ (M ∧ N)`. -/
theorem hexagon_reverse (M N P : 𝕃.Algebra) :
    (L.assoc M N P).inv ≫ (L.braid ((L.smash.obj M).obj N) P).hom ≫ (L.assoc P M N).inv =
      (L.smash.obj M).map (L.braid N P).hom ≫ (L.assoc M P N).inv ≫
        (L.smash.map (L.braid M P).hom).app N := by
  rw [← cancel_mono ((L.assoc P M N).hom ≫ (L.braid P _).hom ≫ (L.assoc M N P).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, braid_braid_assoc, Iso.inv_hom_id]
  rw [L.hexagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp, braid_braid]
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp, braid_braid, CategoryTheory.Functor.map_id]

/-- The triangle: `(1 ∧ λ) ∘ α` on `(M ∧ S) ∧ N` is `λ ∧ 1` after `τ ∧ 1`. -/
theorem assoc_unitMap (M N : 𝕃.Algebra) :
    (L.assoc M L.sphere N).hom ≫ (L.smash.obj M).map (L.unitMap.app N) =
      (L.smash.map ((L.braid M L.sphere).hom ≫ L.unitMap.app M)).app N := by
  have h := L.unitMap.naturality (L.braid M N).hom
  have h' : (L.smash.obj M).map (L.unitMap.app N) ≫ (L.braid M N).hom = _ :=
    L.braid_naturality_right M (L.unitMap.app N)
  dsimp only [Functor.id_obj, Functor.id_map] at h
  rw [← cancel_mono (L.braid M N).hom, Category.assoc, h', ← L.unitMap_assoc,
    reassoc_of% L.hexagon, h, reassoc_of% L.unitMap_assoc, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp]

/-- If `λ` is an isomorphism on `S ∧ S`, then `λ ∘ τ = λ` there. -/
theorem braid_unitMap [IsIso (L.unitMap.app L.sphere)] :
    (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere := by
  have key {X Y : 𝕃.Algebra} [IsIso (L.unitMap.app X)] {f g : X ⟶ Y}
      (h : (L.smash.map f).app L.sphere = (L.smash.map g).app L.sphere) : f = g := by
    have n (f : X ⟶ Y) : (L.smash.map f).app L.sphere ≫ (L.braid Y L.sphere).hom ≫
        L.unitMap.app Y = (L.braid X L.sphere).hom ≫ L.unitMap.app X ≫ f := by
      have n := L.unitMap.naturality f
      dsimp only [Functor.id_obj, Functor.id_map] at n
      rw [reassoc_of% L.braid_naturality_left, n]
    exact (cancel_epi (L.unitMap.app X)).1 <| (cancel_epi (L.braid X L.sphere).hom).1 <|
      (n f).symm.trans ((congrArg (· ≫ _) h).trans (n g))
  have : IsIso (L.unitMap.app ((L.smash.obj L.sphere).obj L.sphere)) := by
    rw [← isIso_comp_left_iff (L.assoc L.sphere L.sphere L.sphere).hom, L.unitMap_assoc]
    infer_instance
  refine key ?_
  have n := L.unitMap.naturality (L.unitMap.app L.sphere)
  dsimp only [Functor.id_obj, Functor.id_map] at n
  rw [← assoc_unitMap, ← L.unitMap_assoc, (cancel_mono _).1 n]

end RefinedNotions.LSpectrum

end
