import Canon.Lemmas.MainEquivalence.Crystals.ShiftSquares
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.AbsoluteLimits

/-!
# Transformations and composites commute with shifts

A functor of stable infinity-categories that preserves small colimits commutes with the shifts of
the homotopy categories in a way that depends only on the functor.  The transformation given by a
homotopy of two such functors is compatible with the shifts, and a composite commutes with them as
its two factors do.

## Main results

* `CategoryTheory.NatTrans.CommShift.of_one`: it is enough to look at the shift by `1`.
* `SatakeTheory.StableHomotopy.commShift_natTrans`: homotopies.
* `SatakeTheory.StableHomotopy.exists_iso_commShift`: equivalent functors.
* `SatakeTheory.StableHomotopy.commShift_comp`: composites.
-/

universe w u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityFoundations InfinityCat

noncomputable section

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D] {F₁ F₂ : C ⥤ D} {τ : F₁ ⟶ F₂}

/-- If a transformation commutes with the shifts by `b` and `a + b`, and the shift by `b` is
faithful, it commutes with the shift by `a`. -/
theorem CommShiftCore.of_add {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    [F₁.CommShift A] [F₂.CommShift A] {a b : A} [(shiftFunctor D b).Faithful]
    (hb : CommShiftCore τ b) (hab : CommShiftCore τ (a + b)) : CommShiftCore τ a where
  shift_comm := by
    ext X
    apply (shiftFunctor D b).map_injective
    have h := hab.shift_app_comm τ X
    have h₁ := (shiftFunctorAdd D a b).inv.naturality (τ.app X)
    have h₂ := τ.naturality ((shiftFunctorAdd C a b).hom.app X)
    have h₃ := hb.shift_app_comm τ (X⟦a⟧)
    dsimp at h₁ h₂ h₃ ⊢
    simp only [Functor.commShiftIso_add, Functor.CommShift.isoAdd_hom_app, Category.assoc,
      ← h₁, ← reassoc_of% h₂, ← reassoc_of% h₃, cancel_epi] at h
    rw [← cancel_mono ((shiftFunctorAdd D a b).inv.app (F₂.obj X))]
    simpa using h

/-- A transformation that commutes with the shift by `1` commutes with all shifts by integers. -/
theorem CommShift.of_one [HasShift C ℤ] [HasShift D ℤ] [F₁.CommShift ℤ] [F₂.CommShift ℤ]
    (h : CommShiftCore τ (1 : ℤ)) : CommShift τ ℤ :=
  .of_core fun n => by
    induction n with
    | zero => exact .zero ℤ
    | succ n ih => exact ih.add h
    | pred n ih => exact .of_add h (by rwa [sub_add_cancel])

end CategoryTheory.NatTrans

namespace CategoryTheory

/-- A transformation of functors that commute with given endofunctors is compatible with these if
it is so at enough objects, up to identifications. -/
theorem app_comp_map_of_essSurj {A B E : Type*} [Category* A] [Category* B] [Category* E]
    {sA : A ⥤ A} {sE : E ⥤ E} {F G : A ⥤ E} (τ : F ⟶ G) (α : sA ⋙ F ⟶ F ⋙ sE)
    (β : sA ⋙ G ⟶ G ⋙ sE) (S : B ⥤ A) [S.EssSurj]
    (hS : ∀ X, ∃ (U : A) (x : U ≅ sA.obj (S.obj X)) (P P' Q Q' : E) (z : P ⟶ sE.obj P')
      (z' : Q ⟶ sE.obj Q') (t : P ⟶ Q) (t' : P' ⟶ Q') (a : F.obj U = P)
      (a' : P' = F.obj (S.obj X)) (b : G.obj U = Q) (b' : Q' = G.obj (S.obj X)),
      z ≫ sE.map t' = t ≫ z' ∧
      F.map x.hom ≫ α.app (S.obj X) = eqToHom a ≫ z ≫ sE.map (eqToHom a') ∧
      G.map x.hom ≫ β.app (S.obj X) = eqToHom b ≫ z' ≫ sE.map (eqToHom b') ∧
      t = eqToHom a.symm ≫ τ.app U ≫ eqToHom b ∧
      t' = eqToHom a' ≫ τ.app (S.obj X) ≫ eqToHom b'.symm) (Y : A) :
    α.app Y ≫ sE.map (τ.app Y) = τ.app (sA.obj Y) ≫ β.app Y := by
  have key (X : B) : α.app (S.obj X) ≫ sE.map (τ.app (S.obj X)) =
      τ.app (sA.obj (S.obj X)) ≫ β.app (S.obj X) := by
    obtain ⟨U, x, P, P', Q, Q', z, z', t, t', a, a', b, b', h, hα, hβ, ht, ht'⟩ := hS X
    subst a a' b b' ht ht'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
      at h hα hβ
    rw [← cancel_epi (F.map x.hom), reassoc_of% hα, h, τ.naturality_assoc, hβ]
  have hY := key (S.objPreimage Y)
  rw [← cancel_epi ((sA ⋙ F).map (S.objObjPreimageIso Y).hom), α.naturality_assoc]
  have h₁ := τ.naturality (S.objObjPreimageIso Y).hom
  have h₂ := τ.naturality (sA.map (S.objObjPreimageIso Y).hom)
  have h₃ := β.naturality (S.objObjPreimageIso Y).hom
  simp only [Functor.comp_map] at h₂ h₃ ⊢
  rw [reassoc_of% h₂, h₃, ← reassoc_of% hY, ← sE.map_comp, ← sE.map_comp, h₁]

end CategoryTheory

namespace InfinityCat

variable {C D E : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory E] {F : C ⟶ D}
  {G : D ⟶ E} [HasShift (hoFunctor.obj C) ℤ] [HasShift (hoFunctor.obj D) ℤ]
  [HasShift (hoFunctor.obj E) ℤ]
  {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}
  {ψ : SuspensionIso D (shiftFunctor (hoFunctor.obj D) (1 : ℤ))}
  {χ : SuspensionIso E (shiftFunctor (hoFunctor.obj E) (1 : ℤ))}

/-- Functors that commute with the shift by suspension squares do so naturally for homotopies. -/
theorem IsSuspensionShift.naturality {hF hF' e} (h : IsSuspensionShift (F := F) hF hF' φ ψ e)
    {F₁ : C ⟶ D} {hF₁ hF₁' f} (k : IsSuspensionShift (F := F₁) hF₁ hF₁' φ ψ f)
    [(hoFunctor.map (suspensionSource C)).toFunctor.EssSurj] (H : C ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ H = F)
    (h₁ : ι₁ ≫ H = F₁) (Y : hoFunctor.obj C) :
    e.hom.app Y ≫ ((hoNatTrans H h₀ h₁).app Y)⟦(1 : ℤ)⟧' =
      (hoNatTrans H h₀ h₁).app (Y⟦(1 : ℤ)⟧) ≫ f.hom.app Y := by
  refine app_comp_map_of_essSurj (sE := shiftFunctor _ (1 : ℤ)) (hoNatTrans H h₀ h₁) e.hom f.hom
    (hoFunctor.map (suspensionSource C)).toFunctor (fun W => ?_) Y
  obtain ⟨w, rfl⟩ : ∃ w : (suspensionDiagrams C : SSet.{u}) _⦋0⦌,
      Truncated.HomotopyCategory.mk w = W := Truncated.HomotopyCategory.mk_surjective W
  let z := homOfVertex w.1
  have K₀ : ι₀ ≫ z ▷ Δ[1] ≫ H = z ≫ F := by rw [← h₀]; rfl
  have K₁ : ι₁ ≫ z ▷ Δ[1] ≫ H = z ≫ F₁ := by rw [← h₁]; rfl
  let v := (suspensionDiagramsMap hF hF').app _ w
  let v' := (suspensionDiagramsMap hF₁ hF₁').app _ w
  let c := MapEdge.mapEdge (z ▷ Δ[1] ≫ H) K₀ K₁
  have hv : diagramVertex (z ≫ F) = v.1 := by
    rw [← ihom_map_app_diagramVertex, diagramVertex_homOfVertex_eq]
    rfl
  have hv' : diagramVertex (z ≫ F₁) = v'.1 := by
    rw [← ihom_map_app_diagramVertex, diagramVertex_homOfVertex_eq]
    rfl
  let d : Edge v.1 v'.1 := c.ofEq hv hv'
  let d' : Edge v v' := Edge.mk ⟨d.edge, edge_mem_fullSubcomplex_of_mem
      (P := {F | IsCoexactTriangle D F ∧ IsZeroVertex D (squareCorner D F 1 0)}) d
      ((vertex_mem_fullSubcomplex_iff_pred _ _).1 v.2)
      ((vertex_mem_fullSubcomplex_iff_pred _ _).1 v'.2)⟩
    (Subtype.ext d.src_eq) (Subtype.ext d.tgt_eq)
  have hd (p) : (evalAt D p).app _ d.edge = (MapEdge.component H h₀ h₁ (z.app _ p)).edge :=
    (evalAt_app_mapEdge (z ▷ Δ[1] ≫ H) K₀ K₁ p).trans (congrArg SSet.yonedaEquiv (by
      rw [← Category.assoc, lift_whiskerRight, const_comp]))
  have hτ {x y : C _⦋0⦌} (hxy : x = y) : edgeHoClass (MapEdge.component H h₀ h₁ y) =
      eqToHom (congrArg (fun a => hoObj (F.app _ a)) hxy.symm) ≫
        (hoNatTrans H h₀ h₁).app (Truncated.HomotopyCategory.mk x) ≫
          eqToHom (congrArg (fun a => hoObj (F₁.app _ a)) hxy) := by
    subst hxy
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  have hconj {a a' a'' b b' b'' : hoFunctor.obj D} (p : a'' = a') (q : a' = a) (m : a ⟶ b)
      (r : b = b') (s : b' = b'') : eqToHom p ≫ (eqToHom q ≫ m ≫ eqToHom r) ≫ eqToHom s =
        eqToHom (p.trans q) ≫ m ≫ eqToHom (r.trans s) := by
    simp
  refine ⟨_, (φ.app _).symm, _, _, _, _, _, _,
    (hoFunctor.map (suspensionTarget D)).toFunctor.map (edgeHoClass d'),
    (hoFunctor.map (suspensionSource D)).toFunctor.map (edgeHoClass d'), _, _, _, _,
    (ψ.inv.naturality (edgeHoClass d')).symm, h _, k _, ?_, ?_⟩
  · rw [hoFunctor_map_edgeHoClass (suspensionTarget D) d' _ (hd (unitSquareVertex 1 1)),
      hτ (evalAt_app_eq_homOfVertex_app w.1 (unitSquareVertex 1 1))]
    exact hconj _ _ _ _ _
  · rw [hoFunctor_map_edgeHoClass (suspensionSource D) d' _ (hd (unitSquareVertex 0 0)),
      hτ (evalAt_app_eq_homOfVertex_app w.1 (unitSquareVertex 0 0))]
    exact hconj _ _ _ _ _

/-- A composite commutes with the shift as its two factors do. -/
theorem IsSuspensionShift.comp {hF hF' e} (h : IsSuspensionShift (F := F) hF hF' φ ψ e)
    {hG hG' f} (k : IsSuspensionShift (F := G) hG hG' ψ χ f)
    {hFG hFG' g} (m : IsSuspensionShift (F := F ≫ G) hFG hFG' φ χ g)
    [(hoFunctor.map (suspensionSource C)).toFunctor.EssSurj]
    (hw : (hoFunctor.map (F ≫ G)).toFunctor =
      (hoFunctor.map F).toFunctor ⋙ (hoFunctor.map G).toFunctor) (Y : hoFunctor.obj C) :
    g.hom.app Y ≫ (eqToHom (Functor.congr_obj hw Y))⟦(1 : ℤ)⟧' =
      eqToHom (Functor.congr_obj hw (Y⟦(1 : ℤ)⟧)) ≫
        (hoFunctor.map G).toFunctor.map (e.hom.app Y) ≫
          f.hom.app ((hoFunctor.map F).toFunctor.obj Y) := by
  let β := Functor.whiskerRight e.hom (hoFunctor.map G).toFunctor ≫
    Functor.whiskerLeft (hoFunctor.map F).toFunctor f.hom
  refine app_comp_eqToHom_of_essSurj (sE := shiftFunctor _ (1 : ℤ)) hw g.hom β
    (hoFunctor.map (suspensionSource C)).toFunctor (fun X => ?_) Y
  have hΦ : (hoFunctor.map (suspensionDiagramsMap hG hG')).toFunctor.obj
      ((hoFunctor.map (suspensionDiagramsMap hF hF')).toFunctor.obj X) =
      (hoFunctor.map (suspensionDiagramsMap hFG hFG')).toFunctor.obj X := by
    have h : suspensionDiagramsMap hF hF' ≫ suspensionDiagramsMap hG hG' =
        suspensionDiagramsMap hFG hFG' := by
      rw [← cancel_mono (suspensionDiagrams E).ι]
      have hι {A B : SSet.{u}} [Quasicategory A] [Quasicategory B] {F : A ⟶ B} (hF hF') :
          suspensionDiagramsMap (F := F) hF hF' ≫ (suspensionDiagrams B).ι =
            (suspensionDiagrams A).ι ≫ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map F :=
        Subcomplex.lift_ι _ _
      simp only [Category.assoc, hι, reassoc_of% hι, Functor.map_comp]
    have h' := congrArg (fun f => (hoFunctor.map f).toFunctor.obj X) h
    simp only [Functor.map_comp] at h'
    exact h'
  have key : ∀ (a b : hoFunctor.obj (suspensionDiagrams E : SSet.{u})) (h : b = a),
      χ.inv.app b = eqToHom (congrArg _ h) ≫ χ.inv.app a ≫
        (shiftFunctor _ (1 : ℤ)).map (eqToHom (congrArg _ h.symm)) := by
    rintro a _ rfl
    simp
  exact ⟨_, (φ.app X).symm, _, _, _, _, _, _, _, _, _, _, _, _, key _ _ hΦ, m X,
    map_map_connecting e f (h X) (k _)⟩

end InfinityCat

namespace SatakeTheory.StableHomotopy

variable {C D E : SSet.{u}} {hC : IsStableCategory C} {hD : IsStableCategory D}
  {hE : IsStableCategory E} [UnivLE.{w, u}]

/-- The canonical commutation with the shift by `1` is by suspension squares. -/
theorem exists_isSuspensionShift_commShift {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F) :
    have := hC.quasicategory
    have := hD.quasicategory
    ∃ (h : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F)
      (h' : ∀ x, IsZeroVertex C x → IsZeroVertex D (F.app _ x)),
      letI := suspensionHasShift hC
      letI := suspensionHasShift hD
      IsSuspensionShift h h' (suspensionShiftIso hC) (suspensionShiftIso hD)
        (@Functor.commShiftIso _ _ _ _ (map hC hD F) ℤ _ _ _ (commShift hC hD hF) 1) := by
  have e : @Functor.commShiftIso _ _ _ _ (map hC hD F) ℤ _ _ _ (commShift hC hD hF) 1 =
      (exists_isSuspensionShift (hC := hC) (hD := hD) hF).choose_spec.choose_spec.choose :=
    Functor.CommShift.ofOne_commShiftIso_one _
  rw [e]
  exact ⟨_, _,
    (exists_isSuspensionShift (hC := hC) (hD := hD) hF).choose_spec.choose_spec.choose_spec⟩

/-- **Transformations of functors that preserve small colimits commute with the shifts.** -/
theorem commShift_natTrans {F G : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    (hG : SSet.PreservesSmallColimits.{w} G) (H : C ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ H = F)
    (h₁ : ι₁ ≫ H = G) :
    letI := commShift hC hD hF
    letI := commShift hC hD hG
    NatTrans.CommShift (natTrans (hC := hC) (hD := hD) H h₀ h₁) ℤ := by
  have := hC.quasicategory
  have := hD.quasicategory
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  let := commShift hC hD hF
  let := commShift hC hD hG
  have := isEquivalence_hoFunctor_suspensionSource hC
  obtain ⟨h, h', he⟩ := exists_isSuspensionShift_commShift (hC := hC) (hD := hD) hF
  obtain ⟨k, k', ke⟩ := exists_isSuspensionShift_commShift (hC := hC) (hD := hD) hG
  exact .of_one ⟨NatTrans.ext (funext (he.naturality ke H h₀ h₁))⟩

omit [UnivLE.{w, u}] in
/-- An invertible homotopy gives an isomorphism of the functors on homotopy categories. -/
theorem isIso_natTrans {F G : C ⟶ D} {H : C ⊗ Δ[1] ⟶ D} (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G)
    (hH : IsInvertibleTransformation H) : IsIso (natTrans (hC := hC) (hD := hD) H h₀ h₁) := by
  have := hD.quasicategory
  refine (NatTrans.isIso_iff_isIso_app _).2 fun X => ?_
  exact (isInvertibleEdge_iff_isIso_homMk (MapEdge.component H h₀ h₁ X.as.as)).1
    ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (hH X.as.as))

/-- Equivalent functors that preserve small colimits are isomorphic on homotopy categories,
compatibly with the shifts. -/
theorem exists_iso_commShift {F G : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    (hG : SSet.PreservesSmallColimits.{w} G) (h : AreNaturallyEquivalent F G) :
    ∃ α : map hC hD F ≅ map hC hD G,
      letI := commShift hC hD hF
      letI := commShift hC hD hG
      NatTrans.CommShift α.hom ℤ := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have := isIso_natTrans (hC := hC) (hD := hD) h₀ h₁ hH
  exact ⟨asIso (natTrans (hC := hC) (hD := hD) H h₀ h₁), commShift_natTrans hF hG H h₀ h₁⟩

/-- **A composite commutes with the shifts as its two factors do.** -/
theorem commShift_comp {F : C ⟶ D} {G : D ⟶ E} (hF : SSet.PreservesSmallColimits.{w} F)
    (hG : SSet.PreservesSmallColimits.{w} G) (hFG : SSet.PreservesSmallColimits.{w} (F ≫ G)) :
    letI := commShift hC hD hF
    letI := commShift hD hE hG
    letI := commShift hC hE hFG
    NatTrans.CommShift (eqToHom (map_comp (hC := hC) (hD := hD) (hE := hE) F G)) ℤ := by
  have := hC.quasicategory
  have := hD.quasicategory
  have := hE.quasicategory
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  let := suspensionHasShift hE
  let := commShift hC hD hF
  let := commShift hD hE hG
  let := commShift hC hE hFG
  have := isEquivalence_hoFunctor_suspensionSource hC
  obtain ⟨h, h', he⟩ := exists_isSuspensionShift_commShift (hC := hC) (hD := hD) hF
  obtain ⟨k, k', ke⟩ := exists_isSuspensionShift_commShift (hC := hD) (hD := hE) hG
  obtain ⟨m, m', me⟩ := exists_isSuspensionShift_commShift (hC := hC) (hD := hE) hFG
  refine .of_one ⟨NatTrans.ext (funext fun X => ?_)⟩
  have key := IsSuspensionShift.comp he ke me (map_comp (hC := hC) (hD := hD) (hE := hE) F G) X
  let W := eqToHom (map_comp (hC := hC) (hD := hD) (hE := hE) F G)
  change ((map hC hE (F ≫ G)).commShiftIso (1 : ℤ)).hom.app X ≫ (W.app X)⟦(1 : ℤ)⟧' =
    W.app (X⟦(1 : ℤ)⟧) ≫ ((map hC hD F ⋙ map hD hE G).commShiftIso (1 : ℤ)).hom.app X
  rw [eqToHom_app, eqToHom_app, Functor.commShiftIso_comp_hom_app]
  exact key

end SatakeTheory.StableHomotopy

end
