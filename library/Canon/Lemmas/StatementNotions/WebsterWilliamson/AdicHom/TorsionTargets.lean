import Canon.Lemmas.Supplements.WebsterWilliamson.AdicFlatSystems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.LevelMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.TorsionSystem

/-!
# Maps from adic systems to systems of torsion elements

Let `N` be an adic system of flat modules, and let `L` be the system of the torsion elements of an
injective sheaf `I`. The maps from `N` to `L` up to the level `m` are the maps from the member of
level `m` to `I`. So they extend to the next level, and the maps that `c` kills are multiples of
`c ^ m`.

## Main definitions and results

* `WebsterWilliamson.torsionPart`: the map to `I`.
* `WebsterWilliamson.exists_restrictLevel_eq`, `WebsterWilliamson.exists_pow_smul_eq`
-/

open CategoryTheory Limits Opposite Supplements.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

/-- Let the elements of an object that `c ^ i` kills be the multiples of `c ^ j`. The maps from its
image under an exact functor to an injective object that `c ^ j` kills are multiples of `c ^ i`. -/
theorem exists_smul_eq_of_hasRoots {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {c i j : ℕ} {V : A} (h : HasRoots c i j V) (h' : c ^ (i + j) • 𝟙 V = 0) {I : B} [Injective I]
    {x : G.obj V ⟶ I} (hx : c ^ j • x = 0) : ∃ y, c ^ i • y = x := by
  have w : (c ^ j • 𝟙 V) ≫ (c ^ i • 𝟙 V) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id, smul_smul, ← pow_add, h']
  have hS : (ShortComplex.mk _ _ w).Exact :=
    (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun X x hx ↦ by
      obtain ⟨Y, q, hq, y, hy⟩ := h x (by simpa [Preadditive.comp_nsmul] using hx)
      exact ⟨Y, q, hq, y, by simpa [Preadditive.comp_nsmul] using hy⟩
  have hx' : G.map (c ^ j • 𝟙 V) ≫ x = 0 := by
    rw [G.map_nsmul, G.map_id, Preadditive.nsmul_comp, Category.id_comp, hx]
  let y : G.obj V ⟶ I := (hS.map G).descToInjective x hx'
  have hy : G.map (c ^ i • 𝟙 V) ≫ y = x := (hS.map G).comp_descToInjective x hx'
  exact ⟨y, by rwa [G.map_nsmul, G.map_id, Preadditive.nsmul_comp, Category.id_comp] at hy⟩

theorem pow_smul_id_of_isAdicSystem {A : Type*} [Category* A] [Abelian A] {c : ℕ} {V : ℕᵒᵖ ⥤ A}
    (hV : IsAdicSystem c V) (m : ℕ) : c ^ m • 𝟙 (V.obj (op m)) = 0 := by
  obtain ⟨w, -⟩ := exact_map_of_le hV m.le_refl
  have e : V.map (homOfLE m.le_refl).op = 𝟙 _ := V.map_id _
  rwa [e, Category.comp_id] at w

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {N L : Sheaf (levelTopology ℕ J) (ModuleCat.{0} R)} {c : ℕ}
  {I : Sheaf J (ModuleCat.{0} R)} (e : (sheafSystem ℕ J _).obj L ≅ (torsionSystem c).obj I)
  (m : ℕ) (p : C)

/-- The map from the member of level `m` to `I` that a map from `N` to the system of the torsion
elements of `I` defines. -/
def torsionPart :
    ((Over.forget ((Prod.sectR m C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj) →+
      (((extendedRestriction J R).obj p).obj (((sheafSystem ℕ J _).obj N).obj (op m)) ⟶ I) :=
  (Preadditive.rightComp _ (e.hom.app (op m) ≫ (torsionι c (op m)).app I)).comp
    ((restrictedMapsEquiv p _ _).symm.toLinearMap ∘ₗ levelPart p le_rfl).toAddMonoidHom

include e in
theorem pow_smul_id_obj : c ^ m • 𝟙 (((sheafSystem ℕ J _).obj L).obj (op m)) = 0 := by
  rw [← cancel_mono (e.hom.app (op m) ≫ (torsionι c (op m)).app I), zero_comp,
    Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul, pow_smul_torsionι,
    comp_zero]

variable {m p}

/-- The restriction of maps of systems to the level before. -/
abbrev restrictLevel
    (β : (Over.forget ((Prod.sectR (m + 1) C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj) :
    (Over.forget ((Prod.sectR m C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj :=
  Functor.whiskerLeft (Over.map (Prod.mkHom (homOfLE m.le_succ) (𝟙 p) :
    (Prod.sectR m C).obj p ⟶ (Prod.sectR (m + 1) C).obj p)).op β

theorem map_comp_torsionPart
    (β : (Over.forget ((Prod.sectR (m + 1) C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj) :
    ((extendedRestriction J R).obj p).map (((sheafSystem ℕ J _).obj N).map
      (homOfLE m.le_succ).op) ≫ torsionPart e m p (restrictLevel β) =
        c • torsionPart e (m + 1) p β := by
  have h : levelPart p le_rfl (restrictLevel β) = levelPart p m.le_succ β :=
    NatTrans.ext (funext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ by
      have h (q : C) (f : q ⟶ p) : ((Prod.sectR m C).map f ≫ Prod.mkHom (homOfLE le_rfl) (𝟙 p)) ≫
          Prod.mkHom (homOfLE m.le_succ) (𝟙 p) =
            (Prod.sectR m C).map f ≫ Prod.mkHom (homOfLE m.le_succ) (𝟙 p) :=
        Prod.hom_ext (Subsingleton.elim _ _) (Category.comp_id _)
      exact congr(restrictedApp β $(h _ W.unop.hom) s)))
  have h₁ := map_comp_levelPart m.le_succ le_rfl β
  have h₂ : ((sheafSystem ℕ J _).obj L).map (homOfLE m.le_succ).op ≫ e.hom.app (op m) ≫
      (torsionι c (op m)).app I = c • e.hom.app (op (m + 1)) ≫ (torsionι c (op (m + 1))).app I := by
    rw [e.hom.naturality_assoc, torsionSystem_map_comp_torsionι, Preadditive.comp_nsmul]
    simp
  refine (congrArg (fun γ ↦ _ ≫ (restrictedMapsEquiv p _ _).symm γ ≫ _) h).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Preadditive.comp_nsmul _ _ _))

variable (hN : IsAdicSystem c ((sheafSystem ℕ J _).obj N))

include hN in
theorem bijective_torsionPart : Function.Bijective (torsionPart (N := N) e m p) := by
  have h₀ := pow_smul_id_of_isAdicSystem hN m
  refine Function.Bijective.comp (g := fun f ↦ f ≫ e.hom.app (op m) ≫ (torsionι c (op m)).app I)
    ⟨fun f g h ↦ (cancel_mono _).1 h, fun f ↦ ?_⟩
      ((restrictedMapsEquiv p _ _).symm.bijective.comp
        (bijective_levelPart hN (pow_smul_id_obj e)))
  obtain ⟨g, hg⟩ := exists_comp_torsionι_eq (c := c) (m := m) (f := f) (by
    rw [← Category.id_comp f, ← Preadditive.nsmul_comp, ← CategoryTheory.Functor.map_id,
      ← Functor.map_nsmul, h₀, Functor.map_zero, zero_comp])
  exact ⟨g ≫ e.inv.app _, by simpa using hg⟩

include e hN in
theorem pow_smul_eq_zero_of_isAdicSystem
    (β : (Over.forget ((Prod.sectR m C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj) :
    c ^ m • β = 0 :=
  (bijective_torsionPart e hN).1 (by
    rw [map_nsmul, map_zero, ← Category.id_comp (torsionPart e m p β), ← Preadditive.nsmul_comp,
      ← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, pow_smul_id_of_isAdicSystem hN,
      Functor.map_zero, zero_comp])

include e hN in
/-- The multiples of a map by `c` vanish, if its restriction to the level before vanishes. -/
theorem smul_eq_zero_of_restrictLevel
    {β : (Over.forget ((Prod.sectR (m + 1) C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj}
    (h : restrictLevel β = 0) : c • β = 0 :=
  (bijective_torsionPart e hN).1 (by
    rw [map_nsmul, map_zero, ← map_comp_torsionPart, h, map_zero, comp_zero])

variable [Injective I] (hN' : IsAdicFlat c ((sheafSystem ℕ J _).obj N))

include e hN'

/-- Maps extend to the next level. -/
theorem exists_restrictLevel_eq
    (β : (Over.forget ((Prod.sectR m C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj) :
    ∃ β', restrictLevel β' = β := by
  let G := (extendedRestriction J R).obj p
  let t := ((sheafSystem ℕ J (ModuleCat.{0} R)).obj N).map (homOfLE m.le_succ).op
  have : Epi t := epi_map_of_le hN'.1 m.le_succ
  obtain ⟨y, hy⟩ := exists_smul_eq_of_hasRoots G (i := 1) (j := m)
    (x := G.map t ≫ torsionPart e m p β) (hN'.2 m)
    (add_comm m 1 ▸ pow_smul_id_of_isAdicSystem hN'.1 (m + 1)) (by
      rw [← Preadditive.nsmul_comp, ← Functor.map_nsmul, ← Category.comp_id t,
        ← Preadditive.comp_nsmul, pow_smul_id_of_isAdicSystem hN'.1 m, comp_zero, G.map_zero,
        zero_comp])
  obtain ⟨β', rfl⟩ := (bijective_torsionPart e hN'.1).2 y
  refine ⟨β', (bijective_torsionPart e hN'.1).1 ((cancel_epi (G.map t)).1 ?_)⟩
  rw [map_comp_torsionPart, ← hy, pow_one]

/-- The maps that `c` kills are multiples of `c ^ m`. -/
theorem exists_pow_smul_eq
    {β : (Over.forget ((Prod.sectR (m + 1) C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj}
    (h : c • β = 0) : ∃ β', c ^ m • β' = β := by
  obtain ⟨y, hy⟩ := exists_smul_eq_of_hasRoots ((extendedRestriction J R).obj p) (j := 1)
    (hasRoots_of_add_eq (hN'.2 m) rfl) (pow_smul_id_of_isAdicSystem hN'.1 (m + 1))
      (x := torsionPart e (m + 1) p β) (by rw [pow_one, ← map_nsmul, h, map_zero])
  obtain ⟨β', rfl⟩ := (bijective_torsionPart e hN'.1).2 y
  exact ⟨β', (bijective_torsionPart e hN'.1).1 (by rw [map_nsmul, hy])⟩

end WebsterWilliamson
