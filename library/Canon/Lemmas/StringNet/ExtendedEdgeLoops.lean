/-
Loops around the vertices and the erasure of an edge on an extended surface.
-/
import Canon.Lemmas.StringNet.EdgeLoops
import Canon.Lemmas.StringNet.ExtendedEdgeNet
import Canon.Lemmas.StringNet.ExtendedLoops

/-!
# Loops around the vertices and the erasure of an edge on an extended surface

Erasing an edge between two ordinary 2-cells of an extended surface does not change the vertices
of the cell decomposition, and the map `StringNet.extendedEraseEdgeNet` carries the loops around
the vertices of the old decomposition to the loops around the vertices of the new one. In the
new 2-cell this is the statement for a closed surface; every other 2-cell, an embedded disc or
not, keeps its sides, so that the loop laid around its vertex, with its crossing of the strand
from the marked point, is unchanged.

## Main results

* `StringNet.crossClose_thread_comp_listMap_eq_of_orbit`: a strand laid around a vertex only
  depends on the objects and morphisms along the orbit of its sides.
* `StringNet.extendedEraseEdgeNet_comp_extendedLoops`: the erasure of the edge carries the loops
  around the vertices to the loops around the vertices.
-/

universe w v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous CombinatorialMapB Function

section Congr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [MonoidalCategory C] in
private theorem comp_eqToHom_eqToHom_eq {X Y Z W : C} (p : X = Y) (φ : Y ⟶ Z) (q : Z = W)
    (r : W = Z) : (eqToHom p ≫ φ ≫ eqToHom q) ≫ eqToHom r = eqToHom p ≫ φ := by
  subst p q
  simp

omit [MonoidalCategory C] in
private theorem comp_eqToHom_trans {X Y Z W : C} (φ : X ⟶ Y)
    (p : Y = Z) (q : Z = W) (r : Y = W) : φ ≫ eqToHom p ≫ eqToHom q = φ ≫ eqToHom r := by
  subst p q
  simp

/-- A strand laid around a vertex, for equal names of the objects. -/
theorem crossClose_eq_of_eqToHom {H₁ H₂ P₁ P₂ W₁ W₂ L₁ L₂ P₁' P₂' Q₁ Q₂ : C} (hH : H₁ = H₂)
    (hP : P₁ = P₂) (hW : W₁ = W₂) (hL : L₁ = L₂) (hP' : P₁' = P₂') (hQ : Q₁ = Q₂)
    {c₁ : H₁ ⊗ P₁ ⟶ P₁ ⊗ H₁} {c₂ : H₂ ⊗ P₂ ⟶ P₂ ⊗ H₂} {cl₁ : 𝟙_ C ⟶ P₁ ⊗ Q₁}
    {cl₂ : 𝟙_ C ⟶ P₂ ⊗ Q₂} {ev₁ : P₁' ⊗ Q₁ ⟶ 𝟙_ C} {ev₂ : P₂' ⊗ Q₂ ⟶ 𝟙_ C}
    {t₁ : P₁ ⊗ W₁ ⟶ L₁ ⊗ P₁'} {t₂ : P₂ ⊗ W₂ ⟶ L₂ ⊗ P₂'} {ψ₁ : H₁ ⟶ W₁} {ψ₂ : H₂ ⟶ W₂}
    (hc : c₁ ≫ eqToHom (by rw [hP, hH]) = eqToHom (by rw [hP, hH]) ≫ c₂)
    (hcl : cl₁ ≫ eqToHom (by rw [hP, hQ]) = cl₂) (hev : ev₁ = eqToHom (by rw [hP', hQ]) ≫ ev₂)
    (ht : t₁ = eqToHom (by rw [hP, hW]) ≫ t₂ ≫ eqToHom (by rw [hL, hP']))
    (hψ : ψ₁ ≫ eqToHom hW = eqToHom hH ≫ ψ₂) :
    crossClose c₁ cl₁ ev₁ t₁ ψ₁ =
      eqToHom hH ≫ crossClose c₂ cl₂ ev₂ t₂ ψ₂ ≫ eqToHom hL.symm := by
  subst hH hP hW hL hP' hQ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hc hcl hev ht hψ ⊢
  subst hc hcl hev ht hψ
  rfl

variable {ι₁ : Type t} {ι₂ : Type t'} {A₁ P₁ S₁ B₁ : ι₁ → C} {A₂ P₂ S₂ B₂ : ι₂ → C}
  (s₁ : ι₁ → ι₁) (s₂ : ι₂ → ι₂) (κ₁ : ∀ i, 𝟙_ C ⟶ S₁ i ⊗ P₁ (s₁ i))
  (κ₂ : ∀ i, 𝟙_ C ⟶ S₂ i ⊗ P₂ (s₂ i)) (c₁ : ∀ i, (P₁ i ⊗ A₁ i) ⊗ S₁ i ⟶ B₁ i)
  (c₂ : ∀ i, (P₂ i ⊗ A₂ i) ⊗ S₂ i ⟶ B₂ i)

/-- A strand laid around a vertex, read through a family of morphisms on the legs, only depends
on the crossing and on the objects and morphisms along the orbit of the sides of the vertex. -/
theorem crossClose_thread_comp_listMap_eq_of_orbit {n₁ n₂ : ℕ} (hn : n₁ = n₂) (i₁ : ι₁)
    (i₂ : ι₂) (hA : ∀ m < n₁, A₁ (s₁^[m] i₁) = A₂ (s₂^[m] i₂))
    (hP : ∀ m ≤ n₁, P₁ (s₁^[m] i₁) = P₂ (s₂^[m] i₂))
    (hS : ∀ m < n₁, S₁ (s₁^[m] i₁) = S₂ (s₂^[m] i₂))
    (hκ : ∀ m < n₁, ∀ h : S₁ (s₁^[m] i₁) ⊗ P₁ (s₁ (s₁^[m] i₁)) =
        S₂ (s₂^[m] i₂) ⊗ P₂ (s₂ (s₂^[m] i₂)),
      κ₁ (s₁^[m] i₁) ≫ eqToHom h = κ₂ (s₂^[m] i₂))
    (hc : ∀ m < n₁, ∃ (e : (P₁ (s₁^[m] i₁) ⊗ A₁ (s₁^[m] i₁)) ⊗ S₁ (s₁^[m] i₁) =
          (P₂ (s₂^[m] i₂) ⊗ A₂ (s₂^[m] i₂)) ⊗ S₂ (s₂^[m] i₂))
        (e' : B₂ (s₂^[m] i₂) = B₁ (s₁^[m] i₁)),
        c₁ (s₁^[m] i₁) = eqToHom e ≫ c₂ (s₂^[m] i₂) ≫ eqToHom e')
    {H₁ H₂ Q₁ Q₂ : C} (hH : H₁ = H₂) (hQ : Q₁ = Q₂) (x₁ : H₁ ⊗ P₁ i₁ ⟶ P₁ i₁ ⊗ H₁)
    (x₂ : H₂ ⊗ P₂ i₂ ⟶ P₂ i₂ ⊗ H₂) (hx : ∀ h h', x₁ ≫ eqToHom h = eqToHom h' ≫ x₂)
    (cl₁ : 𝟙_ C ⟶ P₁ i₁ ⊗ Q₁) (cl₂ : 𝟙_ C ⟶ P₂ i₂ ⊗ Q₂)
    (ev₁ : P₁ (s₁^[n₁] i₁) ⊗ Q₁ ⟶ 𝟙_ C) (ev₂ : P₂ (s₂^[n₂] i₂) ⊗ Q₂ ⟶ 𝟙_ C)
    (ψ₁ : H₁ ⟶ listObj A₁ (List.iterate s₁ i₁ n₁))
    (ψ₂ : H₂ ⟶ listObj A₂ (List.iterate s₂ i₂ n₂))
    (hcl : ∀ h, cl₁ ≫ eqToHom h = cl₂) (hev : ∀ h, ev₁ = eqToHom h ≫ ev₂)
    (hψ : ∀ h, ψ₁ ≫ eqToHom h = eqToHom hH ≫ ψ₂)
    (e : listObj B₂ (List.iterate s₂ i₂ n₂) = listObj B₁ (List.iterate s₁ i₁ n₁)) :
    crossClose x₁ cl₁ ev₁ (thread s₁ κ₁ n₁ i₁) ψ₁ ≫ listMap c₁ (List.iterate s₁ i₁ n₁) =
      eqToHom hH ≫ (crossClose x₂ cl₂ ev₂ (thread s₂ κ₂ n₂ i₂) ψ₂ ≫
        listMap c₂ (List.iterate s₂ i₂ n₂)) ≫ eqToHom e := by
  subst hn
  have hW : listObj A₁ (List.iterate s₁ i₁ n₁) = listObj A₂ (List.iterate s₂ i₂ n₁) :=
    listObj_iterate_eq s₁ s₂ n₁ i₁ i₂ hA
  have hL : listObj (fun j => (P₁ j ⊗ A₁ j) ⊗ S₁ j) (List.iterate s₁ i₁ n₁) =
      listObj (fun j => (P₂ j ⊗ A₂ j) ⊗ S₂ j) (List.iterate s₂ i₂ n₁) :=
    listObj_iterate_eq s₁ s₂ n₁ i₁ i₂ fun m hm => by rw [hA m hm, hP m hm.le, hS m hm]
  have hP₀ : P₁ i₁ = P₂ i₂ := hP 0 (Nat.zero_le _)
  rw [crossClose_eq_of_eqToHom hH hP₀ hW hL (hP n₁ le_rfl) hQ (hx _ _)
      (hcl _) (hev _) (thread_eq_of_orbit s₁ s₂ κ₁ κ₂ n₁ i₁ i₂ hA hP hS hκ _ _) (hψ _),
    listMap_iterate_eq_of_orbit c₁ c₂ s₁ s₂ n₁ i₁ i₂ hc hL e]
  simp

/-- The crossing of the strand from the marked point, for equal names of the boundary value and
of the strand. -/
theorem discCross_comp_eqToHom {y₁ y₂ : Option (Center C)} (hy : y₁ = y₂) {P₁ P₂ : C}
    (hP : P₁ = P₂) (h : P₁ ⊗ discSource y₁ = P₂ ⊗ discSource y₂)
    (h' : discSource y₁ ⊗ P₁ = discSource y₂ ⊗ P₂) :
    discCross y₁ P₁ ≫ eqToHom h = eqToHom h' ≫ discCross y₂ P₂ := by
  subst hy hP
  simp

end Congr

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y' : F' → Option (Center C)}

omit [Preadditive C] in
/-- The vertex with loops in an ordinary 2-cell, read from the unit object. -/
theorem extendedCornerVertex_of_eq_none (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      ((a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ : C))
    (X : E → C) (f : F) {y : Option (Center C)} (hy : y = none)
    (φ : discSource y ⟶ boundaryWord M o base X f) :
    extendedCornerVertex o base a κ X f y φ =
      eqToHom (discSource_eq_unit hy) ≫
        cornerVertex o base a κ X f (eqToHom (discSource_eq_unit hy).symm ≫ φ) := by
  subst hy
  exact ((Category.id_comp _).trans
    (congrArg (cornerVertex o base a κ X f) (Category.id_comp φ))).symm

/-- The hollow vertex of the graph with loops is the vertex with loops of the hollow vertex. -/
theorem hollowVertex_extendedCornerVertex (Y : F → Option (Center C)) (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      ((a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ : C))
    (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) {f : F}
    (hf : Y f = none) :
    hollowVertex Y (fun g => extendedCornerVertex o base a κ X g (Y g) (ψ g)) f =
      cornerVertex o base a κ X f (hollowVertex Y ψ f) := by
  rw [hollowVertex_of_eq _ hf, hollowVertex_of_eq _ hf,
    extendedCornerVertex_of_eq_none a κ X f hf]
  simp

/-- Adding loops around the vertices commutes with the erasure of an edge, at the vertex of the
graph in the new 2-cell. -/
theorem extendedEraseVertex_cornerVertex_of_eq (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (a : V → C) (X : E → C)
    (ψ : ∀ f, discSource (Y' (hc.1.faceMap f)) ⟶ boundaryWord M o base X f) (f' : F')
    (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d)
    (e : boundaryWord M' o' base' (fun e => loopColour o a X (hc.1.edgeMap e)) f' =
      boundaryWord M' o' base'
        (loopColour o' (fun v => a (hc.1.vertEquiv v)) (fun e => X (hc.1.edgeMap e))) f') :
    extendedEraseVertex hc hY (fun b e => signed b (loopColour o a X e))
          (legPairing o (loopColour o a X) d)
          (fun f => extendedCornerVertex o base a
            (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f (Y' (hc.1.faceMap f)) (ψ f))
          f' ≫ eqToHom e =
      extendedCornerVertex o' base' (fun v => a (hc.1.vertEquiv v))
        (fun x => η_ (a (hc.1.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x)))) _)
        (fun e => X (hc.1.edgeMap e)) f' (Y' f')
        (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d) ψ f') := by
  have hy' : Y' f' = none := by rw [hc.eq_faceMap_of_new f' hx, hY]
  have hY2 : Y' (hc.1.faceMap (M.face (M.flip d))) = none := by rw [hc.faceMap_face_flip, hY]
  have key := eraseEdgeVertex_cornerVertex_of_eq hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.2 a X
    (hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ) f' hx e
  rw [eraseEdgeVertex_eq hc, eraseEdgeVertex_eq hc] at key
  simp only [extendedEraseVertex, dif_pos hx]
  rw [extendedCornerVertex_of_eq_none _ _ _ _ hy', eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.assoc, ← key]
  congr 2
  exact eraseVertex_congr_of_new hc _ _
    (hollowVertex_extendedCornerVertex (fun f => Y' (hc.1.faceMap f)) a _ X ψ hY)
    (hollowVertex_extendedCornerVertex (fun f => Y' (hc.1.faceMap f)) a _ X ψ hY2) hx

/-- Adding loops around the vertices commutes with the erasure of an edge, at the vertex of the
graph in a 2-cell that does not meet the erased edge, an embedded disc or not. -/
theorem extendedEraseVertex_cornerVertex_of_ne (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (a : V → C) (X : E → C)
    (ψ : ∀ f, discSource (Y' (hc.1.faceMap f)) ⟶ boundaryWord M o base X f) (f' : F')
    (hx : ι (base' f') ≠ (M.rot⁻¹ * M.flip) d)
    (e : boundaryWord M' o' base' (fun e => loopColour o a X (hc.1.edgeMap e)) f' =
      boundaryWord M' o' base'
        (loopColour o' (fun v => a (hc.1.vertEquiv v)) (fun e => X (hc.1.edgeMap e))) f') :
    extendedEraseVertex hc hY (fun b e => signed b (loopColour o a X e))
          (legPairing o (loopColour o a X) d)
          (fun f => extendedCornerVertex o base a
            (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f (Y' (hc.1.faceMap f)) (ψ f))
          f' ≫ eqToHom e =
      extendedCornerVertex o' base' (fun v => a (hc.1.vertEquiv v))
        (fun x => η_ (a (hc.1.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x)))) _)
        (fun e => X (hc.1.edgeMap e)) f' (Y' f')
        (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d) ψ f') := by
  classical
  obtain ⟨hN, hseg⟩ := apply_iterate_eq_of_map_iterate (hc.map_walk_old f' hx)
  have hv₀ : hc.1.vertEquiv (M'.vert (base' f')) =
      M.vert (base (M.face (ι (base' f')))) := by
    rw [hc.1.vertEquiv_vert, hc.base_old f' hx]
  have hv : ∀ m ≤ minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f'),
      hc.1.vertEquiv (M'.vert ((⇑(M'.rot⁻¹ * M'.flip))^[m] (base' f'))) =
        M.vert ((⇑(M.rot⁻¹ * M.flip))^[m] (base (M.face (ι (base' f'))))) := by
    intro m hm
    cases m with
    | zero => exact hv₀
    | succ m =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', vertEquiv_vert_next hc.1,
        hseg m (by omega)]
  have hy : Y' f' = Y' (hc.1.faceMap (M.face (ι (base' f')))) := by rw [hc.faceMap_face_base' f']
  simp only [extendedEraseVertex, dif_neg hx, extendedCornerVertex, Category.assoc]
  rw [discCornerDress_eq_crossClose, discCornerDress_eq_crossClose]
  have e₀ : listObj (leg M o (loopColour o a X))
        (List.iterate (⇑(M.rot⁻¹ * M.flip)) (base (M.face (ι (base' f'))))
          (minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base (M.face (ι (base' f')))))) =
      listObj (leg M' o' (loopColour o' (fun v => a (hc.1.vertEquiv v))
          (fun e => X (hc.1.edgeMap e))))
        (List.iterate (⇑(M'.rot⁻¹ * M'.flip)) (base' f')
          (minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f'))) :=
    (listObj_eq_of_map
      (fun x => leg_loopColour_eraseEdge hc.1 hc.2.1 a X x rfl) (hc.map_walk_old f' hx)).symm
  rw [crossClose_thread_comp_listMap_eq_of_orbit
    (A₁ := leg M' o' (fun e => X (hc.1.edgeMap e)))
    (P₁ := fun x => ((a (hc.1.vertEquiv (M'.vert x)))ᘁ : C))
    (S₁ := fun x => a (hc.1.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x))))
    (B₁ := leg M' o' (loopColour o' (fun v => a (hc.1.vertEquiv v)) (fun e => X (hc.1.edgeMap e))))
    (A₂ := leg M o X) (P₂ := fun x => ((a (M.vert x))ᘁ : C))
    (S₂ := fun x => a (M.vert ((M.rot⁻¹ * M.flip) x))) (B₂ := leg M o (loopColour o a X))
    (⇑(M'.rot⁻¹ * M'.flip)) (⇑(M.rot⁻¹ * M.flip))
    (fun x => η_ (a (hc.1.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x)))) _)
    (fun x => η_ (a (M.vert ((M.rot⁻¹ * M.flip) x))) _)
    (loopConv o' (fun v => a (hc.1.vertEquiv v)) (fun e => X (hc.1.edgeMap e))) (loopConv o a X)
    hN (base' f') (base (M.face (ι (base' f'))))
    (fun m hm => by rw [leg_eraseEdge hc.1 hc.2.1, hseg m hm])
    (fun m hm => congrArg (fun v => ((a v)ᘁ : C)) (hv m hm))
    (fun m hm => by rw [vertEquiv_vert_next hc.1, hseg m hm])
    (fun m hm h' => coevaluation_comp_eqToHom_vert a
      (by rw [vertEquiv_vert_next hc.1, hseg m hm]) h')
    (fun m hm => loopConv_eraseEdge hc.1 hc.2.1 a X _ (hseg m hm))
    (congrArg discSource hy) (congrArg a hv₀) _
    (discCross (Y' (hc.1.faceMap (M.face (ι (base' f')))))
      ((a (M.vert (base (M.face (ι (base' f'))))))ᘁ))
    (fun h h' => discCross_comp_eqToHom hy (congrArg (fun v => ((a v)ᘁ : C)) hv₀) h h')
    _ (pivotalCoevaluation (a (M.vert (base (M.face (ι (base' f')))))))
    _ (eqToHom (congrArg (fun x => ((a (M.vert x))ᘁ : C) ⊗
        a (M.vert (base (M.face (ι (base' f'))))))
        (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip))
          (x := base (M.face (ι (base' f')))))) ≫
      ε_ (a (M.vert (base (M.face (ι (base' f')))))) _)
    _ (ψ (M.face (ι (base' f'))))
    (fun h' => pivotalCoevaluation_comp_eqToHom_vert a hv₀ h')
    (fun h' => eqToHom_comp_eqToHom_comp_evaluation a hv₀ _ h' _)
    (fun h' => comp_eqToHom_eqToHom_eq _ _ _ h') e₀]
  simp only [Category.assoc]
  exact congrArg (eqToHom _ ≫ ·) (congrArg (crossClose _ _ _ _ _ ≫ ·)
    (comp_eqToHom_trans _ _ _ _))

end Vertex

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y' : F' → Option (Center C)}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- Two coloured graphs on an extended surface with equal colours of the strands and equal
vertices have the same class. -/
theorem extendedMk_eq_extendedMk_of_eqToHom (Y : F → Option (Center C)) {X₁ X₂ : E → C}
    (hX : X₁ = X₂) (ψ₁ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X₁ f)
    (ψ₂ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X₂ f)
    (hψ : ∀ (f : F) (e : boundaryWord M o base X₁ f = boundaryWord M o base X₂ f),
      ψ₁ f ≫ eqToHom e = ψ₂ f) :
    extendedMk k M o base Y X₁ ψ₁ = extendedMk k M o base Y X₂ ψ₂ := by
  subst hX
  congr 1
  funext f
  simpa using hψ f rfl

/-- The erasure of an edge between two ordinary 2-cells carries the loops coloured `a v` around
the vertices `v` of the old decomposition of an extended surface to the loops with the same
colours around the vertices of the new one. -/
theorem extendedEraseEdgeNet_comp_extendedLoops (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (a : V → C) :
    extendedEraseEdgeNet k hc hY ∘ₗ
        extendedLoops k M o base (fun f => Y' (hc.1.faceMap f)) a =
      extendedLoops k M' o' base' Y' (fun v => a (hc.1.vertEquiv v)) ∘ₗ
        extendedEraseEdgeNet k hc hY := by
  refine extendedHom_ext fun X ψ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extendedLoops_mk, extendedEraseEdgeNet_mk,
    extendedEraseEdgeNet_mk, extendedLoops_mk]
  refine extendedMk_eq_extendedMk_of_eqToHom k Y'
    (funext fun e => (loopColour_eraseEdge hc.1 hc.2.1 a X e).symm) _ _ fun f e => ?_
  by_cases hx : ι (base' f) = (M.rot⁻¹ * M.flip) d
  · exact extendedEraseVertex_cornerVertex_of_eq hc hY a X ψ f hx e
  · exact extendedEraseVertex_cornerVertex_of_ne hc hY a X ψ f hx e

/-- The erasure of an edge between two ordinary 2-cells carries a loop around a vertex of the
old decomposition of an extended surface to the loop of the same colour around that vertex of
the new one. -/
theorem extendedEraseEdgeNet_comp_extendedLoops_loopAt
    (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (p' : V') (X : C) :
    extendedEraseEdgeNet k hc hY ∘ₗ
        extendedLoops k M o base (fun f => Y' (hc.1.faceMap f))
          (loopAt (hc.1.vertEquiv p') X) =
      extendedLoops k M' o' base' Y' (loopAt p' X) ∘ₗ extendedEraseEdgeNet k hc hY := by
  rw [extendedEraseEdgeNet_comp_extendedLoops]
  congr 2
  funext v
  dsimp only [loopAt]
  by_cases hv : v = p'
  · rw [if_pos (congrArg hc.1.vertEquiv hv), if_pos hv]
  · rw [if_neg fun hh => hv (hc.1.vertEquiv.injective hh), if_neg hv]

end Net

end StringNet
