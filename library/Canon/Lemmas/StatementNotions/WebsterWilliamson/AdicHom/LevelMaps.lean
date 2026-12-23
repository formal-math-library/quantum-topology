import Canon.Lemmas.Supplements.WebsterWilliamson.TorsionFreeQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.InverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.LevelSite
import Canon.Lemmas.WeightDuality.InducedSheaf

/-!
# Maps from adic systems of sheaves

Let `N` and `L` be projective systems of sheaves, as sheaves on the pairs of a level and an object
of a site. The maps from `N` to `L` up to the level `m` are the compatible families of maps between
their members up to this level. Suppose that `N` is adic: its member of level `i` is the quotient by
`c ^ i` of the later members. If `c ^ i` kills the member of `L` of level `i`, then these maps are
the maps between the members of level `m`.

## Main definitions and results

* `WebsterWilliamson.levelPart`: the restriction to one level of a map up to the level `m`.
* `WebsterWilliamson.exists_levelPart_eq`: the compatible families of maps.
* `WebsterWilliamson.bijective_levelPart`: the maps from an adic system.
-/

open CategoryTheory Limits Opposite Supplements.WebsterWilliamson WeightDuality

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]

/-- A square of maps from restrictions to an object `p`, on sections. -/
theorem map_comp_eq_comp_iff [EssentiallySmall.{0} C] {p : C}
    {N N' L L' : Sheaf J (ModuleCat.{0} R)} (n : N ⟶ N') (l : L ⟶ L')
    (a : ((extendedRestriction J R).obj p).obj N' ⟶ L')
    (b : ((extendedRestriction J R).obj p).obj N ⟶ L) :
    ((extendedRestriction J R).obj p).map n ≫ a = b ≫ l ↔
      ∀ {q : C} (f : q ⟶ p) (s : N.obj.obj (op q)),
        restrictedApp (restrictedMapsEquiv p _ _ a) f (n.hom.app (op q) s) =
          l.hom.app (op q) (restrictedApp (restrictedMapsEquiv p _ _ b) f s) :=
  ⟨fun w {_} f s ↦ (restrictedApp_extendedRestriction_map n a f s).symm.trans
    (congr(restrictedApp (restrictedMapsEquiv p _ _ $w) f s).trans (restrictedApp_comp b l f s)),
  fun w ↦ extendedRestriction_hom_ext fun f s ↦
    (restrictedApp_extendedRestriction_map n a f s).trans
      ((w f s).trans (restrictedApp_comp b l f s).symm)⟩

variable {N L : Sheaf (levelTopology ℕ J) (ModuleCat.{0} R)} {i j m : ℕ} {p : C}

variable (p) in
/-- The restriction to the level `i` of a map of systems up to the level `m`. -/
def levelPart (h : i ≤ m) :
    ((Over.forget ((Prod.sectR m C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj) →ₗ[R]
      ((Over.forget p).op ⋙ (((sheafSystem ℕ J _).obj N).obj (op i)).obj ⟶
        (Over.forget p).op ⋙ (((sheafSystem ℕ J _).obj L).obj (op i)).obj) where
  toFun β := Functor.whiskerLeft (Over.post (Prod.sectR i C) ⋙ Over.map
    (Prod.mkHom (homOfLE h) (𝟙 p) : (Prod.sectR i C).obj p ⟶ (Prod.sectR m C).obj p)).op β
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem levelPart_refl
    (β : (Over.forget ((Prod.sectR m C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj) :
    levelPart p le_rfl β = Functor.whiskerLeft (Over.post (Prod.sectR m C)).op β :=
  NatTrans.ext (funext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    congr(restrictedApp β $(Category.comp_id ((Prod.sectR m C).map W.unop.hom)) s)))

theorem sectR_map_comp {q : ℕ × C} (f : q ⟶ (Prod.sectR m C).obj p) :
    (Prod.sectR q.1 C).map f.2 ≫ Prod.mkHom f.1 (𝟙 p) = f :=
  Prod.hom_ext (Subsingleton.elim _ _) (Category.comp_id _)

/-- Maps of systems up to a level are determined by their restrictions to the levels. -/
theorem levelPart_ext
    {β β' : (Over.forget ((Prod.sectR m C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj}
    (h : ∀ i (hi : i ≤ m), levelPart p hi β = levelPart p hi β') : β = β' := by
  refine NatTrans.ext (funext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  have h' := congr(restrictedApp $(h W.unop.left.1 W.unop.hom.1.le) W.unop.hom.2 s)
  exact congr(restrictedApp β $(sectR_map_comp W.unop.hom) s).symm.trans
    (h'.trans congr(restrictedApp β' $(sectR_map_comp W.unop.hom) s))

variable [EssentiallySmall.{0} C]

/-- The restrictions to two levels are compatible with the transition maps. -/
theorem map_comp_levelPart (h : i ≤ j) (h' : j ≤ m)
    (β : (Over.forget ((Prod.sectR m C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj) :
    ((extendedRestriction J R).obj p).map (((sheafSystem ℕ J _).obj N).map (homOfLE h).op) ≫
        (restrictedMapsEquiv p _ _).symm (levelPart p (h.trans h') β) =
      (restrictedMapsEquiv p _ _).symm (levelPart p h' β) ≫
        ((sheafSystem ℕ J _).obj L).map (homOfLE h).op := by
  refine (map_comp_eq_comp_iff _ _ _ _).2 fun {q} f s ↦ ?_
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let a : (Prod.sectR i C).obj q ⟶ (Prod.sectR j C).obj q := Prod.mkHom (homOfLE h) (𝟙 q)
  let b : (Prod.sectR j C).obj q ⟶ (Prod.sectR m C).obj p :=
    (Prod.sectR j C).map f ≫ Prod.mkHom (homOfLE h') (𝟙 p)
  have e : (Prod.sectR i C).map f ≫ Prod.mkHom (homOfLE (h.trans h')) (𝟙 p) = a ≫ b :=
    Prod.hom_ext (Subsingleton.elim _ _) (Category.id_comp _).symm
  exact congr(restrictedApp β $e (N.obj.map a.op s)).trans (restrictedApp_map β b a s)

/-- A compatible family of maps between the members of two systems up to a level comes from a map of
the systems. -/
theorem exists_levelPart_eq
    (a : ∀ i, i ≤ m → (((extendedRestriction J R).obj p).obj (((sheafSystem ℕ J _).obj N).obj
      (op i)) ⟶ ((sheafSystem ℕ J _).obj L).obj (op i)))
    (ha : ∀ {i j} (h : i ≤ j) (hj : j ≤ m), ((extendedRestriction J R).obj p).map
      (((sheafSystem ℕ J _).obj N).map (homOfLE h).op) ≫ a i (h.trans hj) =
        a j hj ≫ ((sheafSystem ℕ J _).obj L).map (homOfLE h).op) :
    ∃ β : (Over.forget ((Prod.sectR m C).obj p)).op ⋙ N.obj ⟶ (Over.forget _).op ⋙ L.obj,
      ∀ i (hi : i ≤ m), levelPart p hi β = restrictedMapsEquiv p _ _ (a i hi) := by
  refine ⟨{ app W := ModuleCat.ofHom
              (restrictedApp (restrictedMapsEquiv p _ _ (a _ W.unop.hom.1.le)) W.unop.hom.2)
            naturality W W' g := ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_) }, fun i hi ↦
    NatTrans.ext (funext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))⟩
  · let v := g.unop.left
    let f := W.unop.hom
    have hv : v.2 ≫ f.2 = W'.unop.hom.2 := congr(Prod.snd $(Over.w g.unop))
    let j := W'.unop.left.1
    have h : j ≤ W.unop.left.1 := v.1.le
    let x : N.obj.obj (op (j, W.unop.left.2)) := N.obj.map (Prod.mkHom v.1 (𝟙 _)).op s
    let α := restrictedMapsEquiv p _ _ (a j W'.unop.hom.1.le)
    let y := restrictedApp (restrictedMapsEquiv p _ _ (a _ f.1.le)) f.2 s
    have h₁ : restrictedApp α f.2 x = L.obj.map (Prod.mkHom v.1 (𝟙 _)).op y :=
      (map_comp_eq_comp_iff _ _ _ _).1 (ha h f.1.le) f.2 s
    have h₂ : N.obj.map v.op s = N.obj.map (Prod.mkHom (𝟙 j) v.2).op x :=
      congr($(map_mkHom_eq N.obj v) s).symm
    refine congr(restrictedApp α $hv.symm $h₂).trans ((restrictedApp_map α f.2 v.2 x).trans ?_)
    exact (congrArg (L.obj.map (Prod.mkHom (𝟙 j) v.2).op) h₁).trans congr($(map_mkHom_eq L.obj v) y)
  · have h : W.unop.hom ≫ 𝟙 p = W.unop.hom := Category.comp_id _
    exact congr(restrictedApp (restrictedMapsEquiv p _ _ (a i hi)) $h s)

/-- Let `N` be an adic system, and let `c ^ i` kill the member of `L` of level `i`. The maps from
`N` to `L` up to the level `m` are the maps between the members of level `m`. -/
theorem bijective_levelPart {c : ℕ} (hN : IsAdicSystem c ((sheafSystem ℕ J _).obj N))
    (hL : ∀ m : ℕ, c ^ m • 𝟙 (((sheafSystem ℕ J _).obj L).obj (op m)) = 0) :
    Function.Bijective (levelPart (N := N) (L := L) p (le_refl m)) := by
  let G := (extendedRestriction J R).obj p
  let N' := (sheafSystem ℕ J (ModuleCat.{0} R)).obj N
  let L' := (sheafSystem ℕ J (ModuleCat.{0} R)).obj L
  have h₁ {i : ℕ} (h : i ≤ m) : Epi (G.map (N'.map (homOfLE h).op)) :=
    have := epi_map_of_le hN h
    inferInstance
  refine ⟨fun β β' h ↦ levelPart_ext fun i hi ↦ ?_, fun ψ ↦ ?_⟩
  · have := h₁ hi
    refine (restrictedMapsEquiv p _ _).symm.injective
      ((cancel_epi (G.map (N'.map (homOfLE hi).op))).1 ?_)
    rw [map_comp_levelPart hi le_rfl, map_comp_levelPart hi le_rfl, h]
  · let b : G.obj (N'.obj (op m)) ⟶ L'.obj (op m) := (restrictedMapsEquiv p _ _).symm ψ
    have h₂ (i : ℕ) (hi : i ≤ m) : ∃ a : G.obj (N'.obj (op i)) ⟶ L'.obj (op i),
        G.map (N'.map (homOfLE hi).op) ≫ a = b ≫ L'.map (homOfLE hi).op := by
      obtain ⟨w, hw⟩ := exact_map_of_le hN hi
      have : Epi ((ShortComplex.mk _ _ w).map G).g := h₁ hi
      have h₀ : G.map (c ^ i • 𝟙 (N'.obj (op m))) ≫ b ≫ L'.map (homOfLE hi).op = 0 := by
        rw [G.map_nsmul, G.map_id, Preadditive.nsmul_comp, Category.id_comp,
          ← Category.comp_id (L'.map _), ← Preadditive.comp_nsmul, ← Preadditive.comp_nsmul, hL,
          comp_zero, comp_zero]
      exact ⟨(hw.map G).desc _ h₀, (hw.map G).g_desc _ h₀⟩
    choose a ha using h₂
    obtain ⟨β, hβ⟩ := exists_levelPart_eq a fun {i j} h hj ↦ by
      have := h₁ hj
      have hm : (homOfLE (h.trans hj)).op = (homOfLE hj).op ≫ (homOfLE h).op := rfl
      have h₃ := ha i (h.trans hj)
      rw [hm, N'.map_comp, L'.map_comp, G.map_comp, Category.assoc] at h₃
      rw [← cancel_epi (G.map (N'.map (homOfLE hj).op)), h₃, reassoc_of% ha j hj]
    refine ⟨β, (hβ m le_rfl).trans ((LinearEquiv.symm_apply_eq _).1 ?_).symm⟩
    have h₀ := ha m le_rfl
    have hm : (homOfLE (le_refl m)).op = 𝟙 (op m) := rfl
    rw [hm, N'.map_id, L'.map_id, G.map_id, Category.id_comp, Category.comp_id] at h₀
    exact h₀.symm

end WebsterWilliamson
