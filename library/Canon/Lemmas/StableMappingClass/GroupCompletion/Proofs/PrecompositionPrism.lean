import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.Precomposition
import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence

/-!
# Precomposition between given bases, and prisms

Precomposition by a family of edges is read between given bases, composes along families of
triangles and gives homotopies along prisms. Two criteria for isomorphisms in homology that are
used with these maps are recorded as well.

## Main definitions

* `StableMappingClass.GroupCompletion.precompose`: precomposition by a family of edges.
* `StableMappingClass.GroupCompletion.prismHomotopy`: homotopies from maps over prisms.

## Main results

* `StableMappingClass.GroupCompletion.precompose_comp`,
  `StableMappingClass.GroupCompletion.reindex_precompose`.
* `StableMappingClass.GroupCompletion.isHomologyIso_reindex_constant`: a constant family.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open SSet (baseChange.complex)
open CobordismProgram.Descent CobordismProgram.Bisimplicial

noncomputable section

namespace StableMappingClass

namespace IsHomologyIso

variable {k : Type u} [CommRing k] {W X Y Z : SSet.{u}}

/-- A map homotopic to an isomorphism in homology is one. -/
theorem of_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) (hf : IsHomologyIso k f) :
    IsHomologyIso k g := by
  refine ⟨fun n c hc => ?_, fun n z hz e he => ?_⟩
  · obtain ⟨z, hz, e, he⟩ := hf.1 n c hc
    obtain ⟨e', he'⟩ := exists_chainBoundary_eq_sub H z hz
    refine ⟨z, hz, e + e', ?_⟩
    rw [map_add, ← he, he']
    abel
  · obtain ⟨e', he'⟩ := exists_chainBoundary_eq_sub H z hz
    refine hf.2 n z hz (e + e') ?_
    rw [map_add, ← he, he']
    abel

/-- A map with isomorphisms in homology on either side of it is one. -/
theorem of_comp_comp {g : W ⟶ X} {p : X ⟶ Y} {f : Y ⟶ Z} (hgp : IsHomologyIso k (g ≫ p))
    (hpf : IsHomologyIso k (p ≫ f)) : IsHomologyIso k p := by
  refine ⟨fun n c hc => ?_, fun n z hz e he => ?_⟩
  · obtain ⟨z, hz, e, he⟩ := hgp.1 n c hc
    exact ⟨chainMap g n z, isCycle_chainMap g hz, e, by rwa [← chainMap_comp]⟩
  · refine hpf.2 n z hz (chainMap f _ e) ?_
    rw [chainMap_comp, he, chainMap_chainBoundary]

end IsHomologyIso

namespace GroupCompletion

variable {W Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {α : W ⟶ Z}

/-- The end of an edge is its last vertex. -/
theorem δ_zero_eq_lastVertex : SimplexCategory.δ (0 : Fin 2) = lastVertex 1 := by
  ext i
  fin_cases i
  rfl

section Precompose

variable (hα : LiftsUniquely α) {K K' : SSet.{u}} (η : K ⟶ Z.obj (op ⦋1⦌))
  {a a' : K ⟶ Z.obj (op ⦋0⦌)} (h₀ : η ≫ Z.map (SimplexCategory.δ 0).op = a)
  (h₁ : η ≫ Z.map (SimplexCategory.δ 1).op = a')

/-- Precomposition by a family of edges, between given bases. -/
def precompose : (baseChange.complex a (α.app (op ⦋0⦌)) : SSet.{u}) ⟶
    baseChange.complex a' (α.app (op ⦋0⦌)) :=
  reindex (𝟙 K) ((Category.id_comp _).trans h₀) (α.app (op ⦋0⦌)) ≫ precompEdge hα η ≫
    reindex (𝟙 K) ((Category.id_comp _).trans h₁.symm) (α.app (op ⦋0⦌))

include hα h₀ in
/-- The edge over a simplex of the base lifts uniquely with the given end. -/
theorem existsUnique_liftEdge {l : SimplexCategoryᵒᵖ}
    (z : (baseChange.complex a (α.app (op ⦋0⦌)) : SSet.{u}).obj l) :
    ∃! Y, (α.app _).app l Y = η.app l z.1.2 ∧ act W (lastVertex 1) Y = z.1.1 :=
  hα 1 l _ _ (by
    subst h₀
    rw [show (α.app _).app l z.1.1 = (η ≫ Z.map (SimplexCategory.δ 0).op).app l z.1.2 from z.2,
      ← δ_zero_eq_lastVertex]
    rfl)

/-- The value of precomposition, read off any lift of the edge. -/
theorem precompose_app {l : SimplexCategoryᵒᵖ}
    (z : (baseChange.complex a (α.app (op ⦋0⦌)) : SSet.{u}).obj l)
    {Y : (W.obj (op ⦋1⦌)).obj l} (hY₁ : (α.app _).app l Y = η.app l z.1.2)
    (hY₂ : act W (lastVertex 1) Y = z.1.1) :
    ((precompose hα η h₀ h₁).app l z).1 = (act W (SimplexCategory.δ 1) Y, z.1.2) := by
  let y : (baseChange.complex η (α.app (op ⦋1⦌)) : SSet.{u}).obj l := ⟨(Y, z.1.2), hY₁⟩
  have e : (reindex (𝟙 K) ((Category.id_comp _).trans h₀) (α.app (op ⦋0⦌))).app l z =
      (atTarget α η).app l y := by
    refine Subtype.ext (Prod.ext (hY₂.symm.trans ?_) rfl)
    rw [← δ_zero_eq_lastVertex]
    rfl
  exact (congrArg (fun w => ((reindex (𝟙 K) ((Category.id_comp _).trans h₁.symm)
      (α.app (op ⦋0⦌))).app l ((precompEdge hα η).app l w)).1) e).trans
    (congrArg (fun w => ((reindex (𝟙 K) ((Category.id_comp _).trans h₁.symm)
      (α.app (op ⦋0⦌))).app l w).1) (precompEdge_app hα η y))

/-- Precomposition commutes with changing the base. -/
theorem reindex_precompose (c : K' ⟶ K) {η' : K' ⟶ Z.obj (op ⦋1⦌)} (hη : c ≫ η = η')
    {b b' : K' ⟶ Z.obj (op ⦋0⦌)} (k₀ : η' ≫ Z.map (SimplexCategory.δ 0).op = b)
    (k₁ : η' ≫ Z.map (SimplexCategory.δ 1).op = b') (hb : c ≫ a = b) (hb' : c ≫ a' = b') :
    reindex c hb (α.app (op ⦋0⦌)) ≫ precompose hα η h₀ h₁ =
      precompose hα η' k₀ k₁ ≫ reindex c hb' (α.app (op ⦋0⦌)) := by
  subst hη
  ext l z
  obtain ⟨hY₁, hY₂⟩ := (existsUnique_liftEdge hα (c ≫ η) k₀ z).choose_spec.1
  refine Subtype.ext ((precompose_app hα η h₀ h₁ ((reindex c hb (α.app (op ⦋0⦌))).app l z)
    hY₁ hY₂).trans ?_)
  exact (congrArg (fun w => (w.1, c.app l w.2))
    (precompose_app hα (c ≫ η) k₀ k₁ z hY₁ hY₂) :).symm

/-- Composites of edges give composites of precompositions. -/
theorem precompose_comp (ζ : K ⟶ Z.obj (op ⦋2⦌)) {η' η'' : K ⟶ Z.obj (op ⦋1⦌)}
    (e₀ : ζ ≫ Z.map (SimplexCategory.δ 0).op = η) (e₂ : ζ ≫ Z.map (SimplexCategory.δ 2).op = η')
    (e₁ : ζ ≫ Z.map (SimplexCategory.δ 1).op = η'') {a'' : K ⟶ Z.obj (op ⦋0⦌)}
    (k₀ : η' ≫ Z.map (SimplexCategory.δ 0).op = a')
    (k₁ : η' ≫ Z.map (SimplexCategory.δ 1).op = a'')
    (n₀ : η'' ≫ Z.map (SimplexCategory.δ 0).op = a)
    (n₁ : η'' ≫ Z.map (SimplexCategory.δ 1).op = a'') :
    precompose hα η h₀ h₁ ≫ precompose hα η' k₀ k₁ = precompose hα η'' n₀ n₁ := by
  subst e₀ e₁ e₂
  ext l z
  have hv₀ : lastVertex 1 ≫ SimplexCategory.δ (0 : Fin 3) = lastVertex 2 := by
    ext i
    fin_cases i
    rfl
  have hv₁ : lastVertex 1 ≫ SimplexCategory.δ (1 : Fin 3) = lastVertex 2 := by
    ext i
    fin_cases i
    rfl
  have hv₂ : lastVertex 1 ≫ SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
    ext i
    fin_cases i
    rfl
  have hfirst : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
    ext i
    fin_cases i
    rfl
  obtain ⟨Y, ⟨hY₁, hY₂⟩, -⟩ := hα 2 l (ζ.app l z.1.2) z.1.1 (by
    subst h₀
    rw [show (α.app _).app l z.1.1 = ((ζ ≫ Z.map (SimplexCategory.δ 0).op) ≫
        Z.map (SimplexCategory.δ 0).op).app l z.1.2 from z.2, ← hv₀, act_comp,
      ← δ_zero_eq_lastVertex]
    rfl)
  have hedge : ∀ i : Fin 3, (α.app _).app l (act W (SimplexCategory.δ i) Y) =
      act Z (SimplexCategory.δ i) (ζ.app l z.1.2) := fun i => by rw [app_act, hY₁]
  have hout := precompose_app hα _ h₀ h₁ z (hedge 0) (by rw [← act_comp, hv₀, hY₂])
  refine Subtype.ext ((precompose_app hα _ k₀ k₁ _
    (Y := act W (SimplexCategory.δ 2) Y) ?_ ?_).trans ?_)
  · exact (hedge 2).trans (congrArg
      (fun κ => act Z (SimplexCategory.δ 2) (ζ.app l κ)) (congrArg Prod.snd hout).symm)
  · refine Eq.trans ?_ (congrArg Prod.fst hout).symm
    rw [← act_comp, hv₂, act_comp]
  · refine (congrArg₂ Prod.mk (?_ : _ = act W (SimplexCategory.δ 1)
      (act W (SimplexCategory.δ 1) Y)) (congrArg (fun w => w.2) hout :)).trans
      (precompose_app hα _ n₀ n₁ z (hedge 1) (by rw [← act_comp, hv₁, hY₂])).symm
    rw [← act_comp, hfirst, act_comp]

end Precompose

section Prism

variable {R R' B B' K : SSet.{u}} {q : R ⟶ B} {q' : R' ⟶ B'}
  (a : K ⟶ B) (a' : K ⟶ B')

/-- The part over a base times the interval maps to the part over the prism. -/
def toPrism (q : R ⟶ B) :
    (baseChange.complex a q : SSet.{u}) ⊗ Δ[1] ⟶
      baseChange.complex (fst K Δ[1] ≫ a) q :=
  SSet.Subcomplex.lift (lift (fst _ _ ≫ toSource a q) (lift (fst _ _ ≫ toBase a q) (snd _ _))) (by
    rintro l - ⟨⟨z, c⟩, rfl⟩
    exact z.2)

variable (Φ : (baseChange.complex (fst K Δ[1] ≫ a) q : SSet.{u}) ⟶
  baseChange.complex (fst K Δ[1] ≫ a') q')

/-- A map of the parts over a prism gives a homotopy of maps of the parts over the base. -/
def prismHomotopy {g₀ g₁ : (baseChange.complex a q : SSet.{u}) ⟶ baseChange.complex a' q'}
    (e₀ : reindex (a := fst K Δ[1] ≫ a) SSet.ι₀ (by simp) q ≫ Φ ≫ reindex (fst K Δ[1]) rfl q' = g₀)
    (e₁ : reindex (a := fst K Δ[1] ≫ a) SSet.ι₁ (by simp) q ≫ Φ ≫
        reindex (fst K Δ[1]) rfl q' = g₁) :
    SSet.Homotopy g₀ g₁ where
  h := toPrism a q ≫ Φ ≫ reindex (fst K Δ[1]) rfl q'
  h₀ := by
    subst e₀
    ext l z
    rfl
  h₁ := by
    subst e₁
    ext l z
    rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end Prism

/-- For a family that is constant along a simplex the fibre over a vertex includes by an
isomorphism in homology. -/
theorem isHomologyIso_reindex_constant {k : Type u} [Field k] {R B : SSet.{u}} (q : R ⟶ B)
    (b : (Δ[0] : SSet.{u}) ⟶ B) {n : ℕ} (v : (Δ[0] : SSet.{u}) ⟶ Δ[n]) {σ : Δ[n] ⟶ B}
    (hσ : SSet.stdSimplex.isTerminalObj₀.from _ ≫ b = σ) :
    IsHomologyIso k (reindex v rfl q (a := σ)) := by
  subst hσ
  refine isHomologyIso_of_isWeakEquivalence ?_
  let t := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  have h := isSharp_toPoint (toBase b q) t v
  refine (isWeakEquivalence_of_bijective _ (compMap_bijective b (v ≫ t) q)).of_comp_left ?_
  rw [show compMap b (v ≫ t) q ≫ reindex v rfl q (a := t ≫ b) =
    reindex v rfl (toBase b q) (a := t) ≫ compMap b t q from rfl]
  exact h.comp (isWeakEquivalence_of_bijective _ (compMap_bijective b t q))

end GroupCompletion

end StableMappingClass
