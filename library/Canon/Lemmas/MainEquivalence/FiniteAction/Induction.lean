import Canon.Lemmas.CategoryTheory.Monoidal.UnitSplitting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FiniteCohomology
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Descending induction for finitely generated homology

Let `F ⊣ G` be pullback and pushforward along a closed map, `Q` the ideal sheaf, so that there is a
triangle `𝟙 ⟶ G (F 𝟙) ⟶ Q⟦1⟧`. By the projection formula the fibre of `F (G N) ⟶ N` is `K⟦1⟧` with
`G K = G N ⊗ Q`. So let `P` be a class of objects of the target that is closed under tensor products
and contains `Q`, and `H` a homological functor on the source with values in the modules over a
noetherian ring. If `H` vanishes in high degrees on the `N` with `G N` in `P` and is finitely
generated on pullbacks of objects of `P`, it is finitely generated on all such `N`.

## Main results

* `CategoryTheory.Triangulated.isIso_comp_of_section`: the fibre of a retraction.
* `CategoryTheory.Adjunction.exists_triangle_counit`: the fibre of the counit.
* `SatakeTheory.MainEquivalence.finite_of_adjunction`: the induction.
-/

universe v u v' u' w

open CategoryTheory Limits Pretriangulated MonoidalCategory

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The fibre of a retraction** is the cofibre of its section. -/
theorem isIso_comp_of_section {K M N Q : C} {i : K ⟶ M} {p : M ⟶ N} {δ : N ⟶ K⟦(1 : ℤ)⟧}
    (h : Triangle.mk i p δ ∈ distTriang C) {s : N ⟶ M} {q : M ⟶ Q} {γ : Q ⟶ N⟦(1 : ℤ)⟧}
    (h' : Triangle.mk s q γ ∈ distTriang C) (hs : s ≫ p = 𝟙 N) : IsIso (i ≫ q) := by
  have hsq : s ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ h'
  have hip : i ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ h
  have hp : Epi p := (IsSplitEpi.mk' ⟨s, hs⟩).epi
  have hm : Mono s := (IsSplitMono.mk' ⟨p, hs⟩).mono
  have hi : Mono i := Triangle.mono₁ _ h (Triangle.mor₃_eq_zero_of_epi₂ _ h hp)
  have hγ : γ = 0 := Triangle.mor₃_eq_zero_of_mono₁ _ h' hm
  obtain ⟨m, hm⟩ : ∃ m : Q ⟶ M, 𝟙 Q = m ≫ q :=
    Triangle.coyoneda_exact₃ _ h' (𝟙 Q) ((Category.id_comp _).trans hγ)
  obtain ⟨w, hw⟩ : ∃ w : Q ⟶ K, m - m ≫ p ≫ s = w ≫ i :=
    Triangle.coyoneda_exact₂ _ h (m - m ≫ p ≫ s) (by
      change (m - m ≫ p ≫ s) ≫ p = 0
      simp [Preadditive.sub_comp, hs])
  have : IsSplitEpi (i ≫ q) := IsSplitEpi.mk' ⟨w, by
    rw [← Category.assoc, ← hw, Preadditive.sub_comp]
    simp [hsq, ← hm]⟩
  have : Mono (i ≫ q) := Preadditive.mono_of_cancel_zero _ fun {W} x hx => by
    obtain ⟨y, hy⟩ : ∃ y : W ⟶ N, x ≫ i = y ≫ s :=
      Triangle.coyoneda_exact₂ _ h' (x ≫ i) ((Category.assoc _ _ _).trans hx)
    have h₀ : y = 0 := by
      have := congrArg (· ≫ p) hy
      simpa [hip, hs] using this.symm
    rw [← cancel_mono i, hy, h₀, zero_comp, zero_comp]
  exact isIso_of_mono_of_isSplitEpi _

end CategoryTheory.Triangulated

section Adjunction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F : C ⥤ D} [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] {G : D ⥤ C} (adj : F ⊣ G)
  {Q : C} {q : G.obj (F.obj (𝟙_ C)) ⟶ Q⟦(1 : ℤ)⟧} {δ : Q⟦(1 : ℤ)⟧ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧}
  (h : Triangle.mk (adj.unit.app (𝟙_ C)) q δ ∈ distTriang C)

include h

/-- **The fibre of the counit**, from the fibre of the unit at the unit object. -/
theorem CategoryTheory.Adjunction.exists_triangle_counit (N : D)
    [IsIso (adj.projectionMap (G.obj N) (F.obj (𝟙_ C)))] :
    ∃ (K : D) (f : K ⟶ F.obj (G.obj N)) (δ' : N ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk f (adj.counit.app N) δ' ∈ distTriang D ∧
        Nonempty (G.obj (K⟦(-1 : ℤ)⟧) ≅ G.obj N ⊗ Q) := by
  let _ : G.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : G.IsTriangulated := adj.isTriangulated_rightAdjoint
  obtain ⟨K, f, δ', hK⟩ := distinguished_cocone_triangle₁ (adj.counit.app N)
  have h₁ := G.map_distinguished _ hK
  let A := G.obj N
  obtain ⟨t, h₂⟩ : ∃ t : A ⊗ Q⟦(1 : ℤ)⟧ ⟶ (A ⊗ 𝟙_ C)⟦(1 : ℤ)⟧,
      Triangle.mk (A ◁ adj.unit.app (𝟙_ C)) (A ◁ q) t ∈ distTriang C :=
    ⟨_, (tensorLeft A).map_distinguished _ h⟩
  let P : A ⊗ G.obj (F.obj (𝟙_ C)) ≅ G.obj (F.obj A) :=
    asIso (adj.projectionMap A (F.obj (𝟙_ C))) ≪≫
      G.mapIso (Functor.Monoidal.μIso F A (𝟙_ C) ≪≫ F.mapIso (ρ_ A))
  have hu : A ◁ adj.unit.app (𝟙_ C) ≫ P.hom = (ρ_ A).hom ≫ adj.unit.app A := by
    have h₁ := adj.unit.naturality (ρ_ A).hom
    simp only [Functor.id_map, Functor.comp_map] at h₁
    simp only [P, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
      reassoc_of% (adj.whiskerLeft_unit_projectionMap A (𝟙_ C))]
    rw [← G.map_comp, Functor.Monoidal.δ_μ_assoc, ← h₁]
  have h₃ : Triangle.mk (adj.unit.app A) (P.inv ≫ A ◁ q) (t ≫ (ρ_ A).hom⟦(1 : ℤ)⟧' ) ∈
      distTriang C := by
    refine isomorphic_distinguished _ h₂ _ (Triangle.isoMk _ _ (ρ_ A).symm P.symm (Iso.refl _)
      ?_ (Category.comp_id _) ?_)
    · change adj.unit.app A ≫ P.inv = (ρ_ A).inv ≫ A ◁ adj.unit.app (𝟙_ C)
      rw [Iso.comp_inv_eq, Category.assoc, hu, Iso.inv_hom_id_assoc]
    · exact ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·)
        ((shiftFunctor C (1 : ℤ)).mapIso (ρ_ A)).hom_inv_id).trans (Category.comp_id t))).trans
          (Category.id_comp t).symm
  have h₄ := Triangulated.isIso_comp_of_section h₁ h₃ (adj.right_triangle_components N)
  let e : G.obj K ≅ A ⊗ Q⟦(1 : ℤ)⟧ := @asIso _ _ _ _ _ h₄
  exact ⟨K, f, δ', hK, ⟨(G.commShiftIso (-1 : ℤ)).app K ≪≫ (shiftFunctor C (-1 : ℤ)).mapIso
    (e ≪≫ ((tensorLeft A).commShiftIso (1 : ℤ)).app Q) ≪≫
      (shiftFunctorCompIsoId C 1 (-1) (by norm_num)).app _⟩⟩

/-- **Descending induction along a closed map.** -/
theorem SatakeTheory.MainEquivalence.finite_of_adjunction {Λ : Type w} [Ring Λ] [IsNoetherianRing Λ]
    (H : D ⥤ ModuleCat.{w} Λ) [H.IsHomological] {P : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] (hP : ∀ A B, P A → P B → P (A ⊗ B)) (hQ : P Q)
    (hproj : ∀ A, IsIso (adj.projectionMap A (F.obj (𝟙_ C)))) (d : ℤ)
    (h₀ : ∀ N, P (G.obj N) → ∀ m, d < m → Subsingleton (H.obj (N⟦m⟧)))
    (h₁ : ∀ A, P A → ∀ m : ℤ, Module.Finite Λ (H.obj ((F.obj A)⟦m⟧)))
    {N : D} (hN : P (G.obj N)) (m : ℤ) : Module.Finite Λ (H.obj (N⟦m⟧)) := by
  suffices key : ∀ n : ℕ, ∀ N, P (G.obj N) → ∀ m : ℤ, d - n < m →
      Module.Finite Λ (H.obj (N⟦m⟧)) from key (d - m + 1).toNat N hN m (by omega)
  intro n
  induction n with
  | zero =>
    intro N hN m hm
    have := h₀ N hN m (by simpa using hm)
    infer_instance
  | succ n ih =>
    intro N hN m hm
    have := hproj (G.obj N)
    obtain ⟨K, f, δ', hK, ⟨i⟩⟩ := adj.exists_triangle_counit h N
    have e : (K⟦(-1 : ℤ)⟧)⟦m + 2⟧ ≅ K⟦(1 : ℤ)⟧⟦m⟧ :=
      (shiftFunctorAdd' D (-1) (m + 2) (1 + m) (by ring)).symm.app K ≪≫
        (shiftFunctorAdd D 1 m).app K
    have := ih _ (P.prop_of_iso i.symm (hP _ _ hN hQ)) (m + 2) (by push_cast at hm; omega)
    exact @CoarseFunctor.Fibres.finite_of_exact _ _ _ _ (H.map_distinguished_exact _
      (Triangle.shift_distinguished _ (rot_of_distTriang _ hK) m)) (h₁ _ hN m)
      (Module.Finite.equiv (H.mapIso e).toLinearEquiv)

end Adjunction
