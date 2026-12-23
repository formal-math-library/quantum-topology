import Canon.Lemmas.Subfactor.HilbertGraph.Model
import Canon.Lemmas.Subfactor.HilbertGraph.Summand
import Mathlib.CategoryTheory.Retract

/-!
# Summands and irreducible bimodules on the bounded vectors

Let `Y` be a bimodule of von Neumann algebras whose bounded vectors are the algebraic bimodule `V`.
The direct summands of `Y` are those of `V`, with the same isomorphisms between them, and if `V` is
semisimple, then `Y` is irreducible exactly if `V` is simple.

## Main results

* `VonNeumannAlgebra.Bimodule.Model.nonempty_iso_iff`: isomorphisms.
* `VonNeumannAlgebra.Bimodule.Model.exists_summand`,
  `VonNeumannAlgebra.Bimodule.Model.exists_submodule`: direct summands.
* `VonNeumannAlgebra.Bimodule.Model.isIrreducible_iff_isSimpleModule`: irreducible bimodules.
-/

universe u

open CategoryTheory TensorProduct MulOpposite

noncomputable section

namespace VonNeumannAlgebra.Bimodule

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- The morphisms of bimodules as a vector space. -/
def homsEquiv (Y Y' : Bimodule M N) : (Y ⟶ Y') ≃ homs Y Y' where
  toFun F := ⟨F.toCLM, F.comp_left, F.comp_right⟩
  invFun F := ⟨F.1, F.2.1, F.2.2⟩

namespace Model

variable {A B : Type u} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  {f : A →ₐ[ℂ] M.toStarSubalgebra} {g : B →ₐ[ℂ] N.toStarSubalgebra} {S : StandardForm N}
  {V V' V'' : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)} {Y Y' Y'' : Bimodule M N}

section Functor

variable (m : Model f g S V Y) (m' : Model f g S V' Y') (m'' : Model f g S V'' Y'')
  (hf : Function.Surjective f) (hg : Function.Surjective g)

/-- The morphisms of the bimodules and of the algebraic bimodules. -/
def mapEquiv : (Y ⟶ Y') ≃ (V ⟶ V') :=
  (homsEquiv Y Y').trans (homEquiv m m' hf hg).toEquiv

/-- The value of the map of a morphism. -/
theorem vec_mapEquiv (F : Y ⟶ Y') (v : V) :
    (m'.vec ((mapEquiv m m' hf hg F).hom v)).1 = F.toCLM ∘L (m.vec v).1 :=
  vec_homEquiv (hf := hf) (hg := hg) (homsEquiv Y Y' F) v

/-- The map of the identity. -/
theorem mapEquiv_id : mapEquiv m m hf hg (𝟙 Y) = 𝟙 V :=
  ModuleCat.hom_ext <| LinearMap.ext fun v => m.vec.injective <| Subtype.ext <|
    (vec_mapEquiv m m hf hg (𝟙 Y) v).trans (ContinuousLinearMap.id_comp _)

/-- The map of a composite. -/
theorem mapEquiv_comp (F : Y ⟶ Y') (G : Y' ⟶ Y'') :
    mapEquiv m m'' hf hg (F ≫ G) = mapEquiv m m' hf hg F ≫ mapEquiv m' m'' hf hg G :=
  ModuleCat.hom_ext <| LinearMap.ext fun v => m''.vec.injective <| Subtype.ext <| by
    rw [vec_mapEquiv, ModuleCat.hom_comp, LinearMap.comp_apply, vec_mapEquiv, vec_mapEquiv]
    rfl

include m m' hf hg in
/-- **Isomorphisms.** Two bimodules are isomorphic exactly if their algebraic bimodules are. -/
theorem nonempty_iso_iff : Nonempty (Y ≅ Y') ↔ Nonempty (V ≅ V') := by
  refine ⟨fun ⟨i⟩ => ⟨⟨mapEquiv m m' hf hg i.hom, mapEquiv m' m hf hg i.inv, ?_, ?_⟩⟩, fun ⟨i⟩ =>
    ⟨⟨(mapEquiv m m' hf hg).symm i.hom, (mapEquiv m' m hf hg).symm i.inv,
      (mapEquiv m m hf hg).injective ?_, (mapEquiv m' m' hf hg).injective ?_⟩⟩⟩
  · rw [← mapEquiv_comp, i.hom_inv_id, mapEquiv_id]
  · rw [← mapEquiv_comp, i.inv_hom_id, mapEquiv_id]
  · rw [mapEquiv_comp m m' m, Equiv.apply_symm_apply, Equiv.apply_symm_apply, i.hom_inv_id,
      mapEquiv_id]
  · rw [mapEquiv_comp m' m m', Equiv.apply_symm_apply, Equiv.apply_symm_apply, i.inv_hom_id,
      mapEquiv_id]

include m hf hg in
/-- **Direct summands, from the algebra.** A direct summand of the algebraic bimodule is that of a
direct summand. -/
theorem exists_summand {V₀ : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)} (j : V₀ ⟶ V) (p : V ⟶ V₀)
    (hjp : j ≫ p = 𝟙 V₀) : ∃ (Y₀ : Bimodule M N) (i : Y₀ ⟶ Y) (r : Y ⟶ Y₀),
      i ≫ r = 𝟙 Y₀ ∧ Nonempty (Model f g S V₀ Y₀) := by
  have he : (p ≫ j) ≫ p ≫ j = p ≫ j := by
    rw [Category.assoc, ← Category.assoc j p j, hjp, Category.id_comp]
  obtain ⟨Y₀, i, r, hir, hri⟩ := exists_splitting ((mapEquiv m m hf hg).symm (p ≫ j))
    ((mapEquiv m m hf hg).injective (by
      rw [mapEquiv_comp m m m, Equiv.apply_symm_apply, he]))
  refine ⟨Y₀, i, r, hir, ⟨m.ofRetract i r hir j p hjp fun v => ?_⟩⟩
  rw [hri, ← vec_mapEquiv m m hf hg, Equiv.apply_symm_apply]
  rfl

include m hf hg in
/-- **Direct summands, from the bimodule.** A direct summand has as its bounded vectors a direct
summand of the algebraic bimodule. -/
theorem exists_submodule {Y₀ : Bimodule M N} (i : Y₀ ⟶ Y) (r : Y ⟶ Y₀) (hir : i ≫ r = 𝟙 Y₀) :
    ∃ V₀ : Submodule (A ⊗[ℂ] Bᵐᵒᵖ) V, Nonempty (Model f g S (ModuleCat.of _ V₀) Y₀) := by
  let e : V ⟶ V := mapEquiv m m hf hg (r ≫ i)
  have he : ∀ v, e.hom (e.hom v) = e.hom v := fun v => by
    have h : e ≫ e = e := by
      rw [← mapEquiv_comp, Category.assoc, ← Category.assoc i r i, hir, Category.id_comp]
    exact congrArg (fun φ : V ⟶ V => φ.hom v) h
  refine ⟨LinearMap.range e.hom, ⟨m.ofRetract i r hir
    (ModuleCat.ofHom (LinearMap.range e.hom).subtype) (ModuleCat.ofHom e.hom.rangeRestrict)
    (ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext ?_) fun v =>
      vec_mapEquiv m m hf hg (r ≫ i) v⟩⟩
  obtain ⟨_, v, rfl⟩ := v
  exact he v

end Functor

/-- **Irreducible bimodules.** If the algebraic bimodule is semisimple, the bimodule is irreducible
exactly if the algebraic bimodule is simple. -/
theorem isIrreducible_iff_isSimpleModule (m : Model f g S V Y) (hf : Function.Surjective f)
    (hg : Function.Surjective g) [IsSemisimpleModule (A ⊗[ℂ] Bᵐᵒᵖ) V] :
    Y.IsIrreducible ↔ IsSimpleModule (A ⊗[ℂ] Bᵐᵒᵖ) V := by
  have hnt : Nontrivial Y.space ↔ Nontrivial V := by
    rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial, not_iff_not]
    refine ⟨fun _ => ⟨fun v w => m.vec.injective (Subtype.ext (ContinuousLinearMap.ext fun x =>
      Subsingleton.elim _ _))⟩, fun _ => ⟨fun x y => ?_⟩⟩
    have h : (1 : Y.space →L[ℂ] Y.space) = 0 := m.ext_vec fun v => by
      rw [Subsingleton.elim v 0, map_zero]
      exact (ContinuousLinearMap.comp_zero _).trans (ContinuousLinearMap.comp_zero _).symm
    exact (congrArg (fun F : Y.space →L[ℂ] Y.space => F x) h).trans
      (congrArg (fun F : Y.space →L[ℂ] Y.space => F y) h).symm
  rw [isIrreducible_iff, hnt]
  refine ⟨fun ⟨hV, h⟩ => ?_, fun h => ⟨IsSimpleModule.nontrivial (A ⊗[ℂ] Bᵐᵒᵖ) V, fun e he => ?_⟩⟩
  · refine (isSimpleModule_iff _ _).2 { eq_bot_or_eq_top := fun W => ?_ }
    obtain ⟨W', hW⟩ := exists_isCompl W
    let p : V ⟶ V := ModuleCat.ofHom (W.projection W' hW)
    have hp : p ≫ p = p := ModuleCat.hom_ext <| LinearMap.ext fun v =>
      Submodule.projection_apply_of_mem_left hW (Submodule.projection_apply_mem hW v)
    have hF : ∀ v, (m.vec (p.hom v)).1 =
        ((mapEquiv m m hf hg).symm p).toCLM ∘L (m.vec v).1 := fun v => by
      rw [← vec_mapEquiv m m hf hg, Equiv.apply_symm_apply]
    refine (h ((mapEquiv m m hf hg).symm p) ((mapEquiv m m hf hg).injective (by
      rw [mapEquiv_comp m m m, Equiv.apply_symm_apply, hp]))).imp (fun h0 => ?_) fun h1 => ?_
    · refine (Submodule.eq_bot_iff W).2 fun v hv => ?_
      have h2 := hF v
      rw [h0, ContinuousLinearMap.zero_comp] at h2
      exact (Submodule.projection_apply_of_mem_left hW hv).symm.trans
        ((map_eq_zero_iff _ m.vec.injective).1 (Subtype.ext h2))
    · refine Submodule.eq_top_iff'.2 fun v => ?_
      have h2 : p = 𝟙 V := by
        rw [← mapEquiv_id m hf hg, ← h1, Equiv.apply_symm_apply]
      have h3 := Submodule.projection_apply_mem hW v
      rwa [show W.projection W' hW v = v from congrArg (fun φ : V ⟶ V => φ.hom v) h2] at h3
  · let p : V ⟶ V := mapEquiv m m hf hg e
    have hp : ∀ v, p.hom (p.hom v) = p.hom v := fun v => by
      have h2 : p ≫ p = p := by rw [← mapEquiv_comp, he]
      exact congrArg (fun φ : V ⟶ V => φ.hom v) h2
    refine (eq_bot_or_eq_top (LinearMap.ker p.hom)).symm.imp (fun h0 => ?_) fun h1 => ?_
    · refine m.ext_vec fun v => ?_
      rw [← vec_mapEquiv m m hf hg, show (mapEquiv m m hf hg e).hom v = 0 from
        LinearMap.mem_ker.1 (h0 ▸ Submodule.mem_top), map_zero, ContinuousLinearMap.zero_comp]
      rfl
    · refine (mapEquiv m m hf hg).injective ?_
      rw [mapEquiv_id]
      exact ModuleCat.hom_ext <| LinearMap.ext fun v => LinearMap.ker_eq_bot.1 h1 (hp v)

section Semisimple

variable (m : Model f g S V Y) (hf : Function.Surjective f) (hg : Function.Surjective g)
  [IsSemisimpleModule (A ⊗[ℂ] Bᵐᵒᵖ) V]

include m hf hg

/-- A submodule of the algebraic bimodule is that of a direct summand. -/
theorem exists_retract (V₀ : Submodule (A ⊗[ℂ] Bᵐᵒᵖ) V) : ∃ Y₀ : Bimodule M N,
    Nonempty (Retract Y₀ Y) ∧ Nonempty (Model f g S (ModuleCat.of _ V₀) Y₀) := by
  obtain ⟨V₁, hV⟩ := exists_isCompl V₀
  obtain ⟨Y₀, i, r, hir, hm⟩ := m.exists_summand hf hg (V₀ := ModuleCat.of _ V₀)
    (ModuleCat.ofHom V₀.subtype) (ModuleCat.ofHom (V₀.projectionOnto V₁ hV))
    (ModuleCat.hom_ext <| LinearMap.ext fun v => Submodule.projectionOnto_apply_left hV v)
  exact ⟨Y₀, ⟨⟨i, r, hir⟩⟩, hm⟩

/-- A simple submodule of the algebraic bimodule is that of an irreducible direct summand. -/
theorem exists_isIrreducible (V₀ : Submodule (A ⊗[ℂ] Bᵐᵒᵖ) V)
    (h : IsSimpleModule (A ⊗[ℂ] Bᵐᵒᵖ) V₀) : ∃ Y₀ : Bimodule M N, Y₀.IsIrreducible ∧
      Nonempty (Retract Y₀ Y) ∧ Nonempty (Model f g S (ModuleCat.of _ V₀) Y₀) := by
  obtain ⟨Y₀, hr, ⟨m₀⟩⟩ := m.exists_retract hf hg V₀
  have : IsSemisimpleModule (A ⊗[ℂ] Bᵐᵒᵖ) (ModuleCat.of (A ⊗[ℂ] Bᵐᵒᵖ) V₀) :=
    inferInstanceAs (IsSemisimpleModule (A ⊗[ℂ] Bᵐᵒᵖ) V₀)
  exact ⟨Y₀, (m₀.isIrreducible_iff_isSimpleModule hf hg).2 h, hr, ⟨m₀⟩⟩

/-- The bounded vectors of an irreducible direct summand are a simple submodule. -/
theorem exists_isSimpleModule {Y₀ : Bimodule M N} (h : Y₀.IsIrreducible) (r : Retract Y₀ Y) :
    ∃ V₀ : Submodule (A ⊗[ℂ] Bᵐᵒᵖ) V, IsSimpleModule (A ⊗[ℂ] Bᵐᵒᵖ) V₀ ∧
      Nonempty (Model f g S (ModuleCat.of _ V₀) Y₀) := by
  obtain ⟨V₀, ⟨m₀⟩⟩ := m.exists_submodule hf hg r.i r.r r.retract
  have : IsSemisimpleModule (A ⊗[ℂ] Bᵐᵒᵖ) (ModuleCat.of (A ⊗[ℂ] Bᵐᵒᵖ) V₀) :=
    inferInstanceAs (IsSemisimpleModule (A ⊗[ℂ] Bᵐᵒᵖ) V₀)
  exact ⟨V₀, (m₀.isIrreducible_iff_isSimpleModule hf hg).1 h, ⟨m₀⟩⟩

end Semisimple

end Model

end VonNeumannAlgebra.Bimodule
