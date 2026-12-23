/-
Boundary walks carried along functions of darts, and the vertices they carry.
-/
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# Walks carried along functions of darts

The boundary walks of a combinatorial map determine it: a map with the darts, edges and walks of
the erasure of an edge is that erasure.  Turning a vertex and contracting two vertices commute
with functions of the darts that carry the legs.

* `TuraevViro.Excision.isEdgeErasure_of_walks`: an erasure recognised by its walks.
* `TuraevViro.Excision.turnWalk_eq_turnList`, `TuraevViro.Excision.contract_map`: turning and
  contracting vertices along lists of legs.
-/

open CategoryTheory MonoidalCategory Autonomous StringNet Function

universe v u t

namespace TuraevViro.Excision

section Walk

variable {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

/-- A walk begins with its dart. -/
theorem head?_walk (M : CombinatorialMapB D V E F) (c : D) : (walk M c).head? = some c := by
  rw [walk, CombinatorialMapB.iterate_eq_cons_tail _ _ (walk_period_pos M c)]
  rfl

/-- The walk from a later side is the rotated walk. -/
theorem walk_iterate (M : CombinatorialMapB D V E F) (c : D) (n : ℕ) :
    walk M ((⇑(M.rot⁻¹ * M.flip))^[n] c) = (walk M c).rotate n := by
  rw [walk, walk, minimalPeriod_apply_iterate ((M.rot⁻¹ * M.flip).injective.mem_periodicPts c),
    CombinatorialMapB.iterate_iterate_minimalPeriod]

/-- A walk cut in two pieces is read from the second piece. -/
theorem exists_walk_rotate {c : D} {L₁ L₂ : List D} (h : walk M c = L₁ ++ L₂) :
    ∃ c', M.face c' = M.face c ∧ walk M c' = L₂ ++ L₁ := by
  refine ⟨(⇑(M.rot⁻¹ * M.flip))^[L₁.length] c, ?_, ?_⟩
  · exact ((M.face_eq_iff _ _).2 ⟨(L₁.length : ℤ),
      by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩).symm
  · rw [walk_iterate, h, List.rotate_append_length_eq]

/-- A walk cut before one of its sides is read from that side. -/
theorem walk_eq_cons_of_split {c b : D} {L₁ L₂ : List D} (h : walk M c = L₁ ++ b :: L₂) :
    M.face b = M.face c ∧ walk M b = b :: (L₂ ++ L₁) := by
  obtain ⟨c', hc, hw⟩ := exists_walk_rotate h
  have hb : c' = b := Option.some.inj ((head?_walk M c').symm.trans (by rw [hw]; rfl))
  subst hb
  exact ⟨hc, hw⟩

omit [Finite D''] in
/-- Walks with one image follow each other step by step. -/
theorem iterate_eq_of_map_walk {ι : D' → D''} {κ : D → D''} {c' : D'} {c : D}
    (h : (walk M' c').map ι = (walk M c).map κ) (n : ℕ) :
    ι ((⇑(M'.rot⁻¹ * M'.flip))^[n] c') = κ ((⇑(M.rot⁻¹ * M.flip))^[n] c) := by
  have hrot : ((walk M' c').rotate n).map ι = ((walk M c).rotate n).map κ := by
    rw [List.map_rotate, List.map_rotate, h]
  rw [← walk_iterate, ← walk_iterate] at hrot
  have := congrArg List.head? hrot
  rw [List.head?_map, List.head?_map, head?_walk, head?_walk] at this
  exact Option.some.inj this

/-- A walk with the image of a walk has it from every side. -/
theorem map_walk_of_map_walk {ι : D' → D} {c' x : D'} {c : D}
    (h : (walk M' c').map ι = walk M c) (hx : M'.face x = M'.face c') :
    M.face (ι x) = M.face c ∧ (walk M' x).map ι = walk M (ι x) := by
  obtain ⟨n, hn⟩ := ((M'.face_eq_iff c' x).1 hx.symm).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hn
  have hι : ι x = (⇑(M.rot⁻¹ * M.flip))^[n] c :=
    hn ▸ iterate_eq_of_map_walk (M := M) (M' := M') (κ := id) (by rw [h, List.map_id]) n
  refine ⟨?_, ?_⟩
  · rw [hι]
    exact ((M.face_eq_iff _ _).2 ⟨(n : ℤ),
      by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩).symm
  · rw [hι, ← hn, walk_iterate, walk_iterate, List.map_rotate, h]

variable {M₂ : CombinatorialMapB D'' V'' E'' F''} {ι₂ : D'' → D} {ι : D' → D} {d : D}

/-- **An erasure is recognised by its walks.** -/
theorem isEdgeErasure_of_walks (h : M.IsEdgeErasure M₂ ι₂ d) (hι : Injective ι)
    (hrange : Set.range ι = {d, M.flip d}ᶜ) (hflip : ∀ x, ι (M'.flip x) = M.flip (ι x))
    (hwalk : ∀ f : F', ∃ (c : D') (c₂ : D''),
      M'.face c = f ∧ (walk M' c).map ι = (walk M₂ c₂).map ι₂) :
    M.IsEdgeErasure M' ι d where
  vert_ne := h.vert_ne
  face_ne := h.face_ne
  injective := hι
  range_eq := hrange
  flip_apply := hflip
  rot_apply x := by
    obtain ⟨z, hz⟩ : ∃ z, (M'.rot⁻¹ * M'.flip) z = x := ⟨_, (M'.rot⁻¹ * M'.flip).apply_symm_apply x⟩
    obtain ⟨c, c₂, hc, hw⟩ := hwalk (M'.face z)
    obtain ⟨i, hi⟩ := ((M'.face_eq_iff c z).1 hc).exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hi
    obtain ⟨n, hn, hm⟩ := h.rot_apply ((⇑(M₂.rot⁻¹ * M₂.flip))^[i + 1] c₂)
    have h0 : ι z = ι₂ ((⇑(M₂.rot⁻¹ * M₂.flip))^[i] c₂) := hi ▸ iterate_eq_of_map_walk hw i
    have h1 : ι x = ι₂ ((⇑(M₂.rot⁻¹ * M₂.flip))^[i + 1] c₂) := by
      rw [← hz, ← hi, ← iterate_succ_apply' (⇑(M'.rot⁻¹ * M'.flip))]
      exact iterate_eq_of_map_walk hw (i + 1)
    have h2 : ι (M'.rot x) = ι₂ (M₂.rot ((⇑(M₂.rot⁻¹ * M₂.flip))^[i + 1] c₂)) := by
      rw [iterate_succ_apply', ← hz]
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      rw [hflip, h.flip_apply, h0]
    exact ⟨n, by rw [h2, hn, h1], fun m hm' => by rw [h1]; exact hm m hm'⟩

end Walk

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Contracting two vertices along their first legs commutes with a function of the legs. -/
theorem contract_map {L L' : Type t} {A : L' → C} {B : L → C} {ι : L' → L}
    (hA : ∀ x, A x = B (ι x)) {x y : L'} {l₁ l₂ : List L'} {x' y' : L} {l₁' l₂' : List L}
    (hx : ι x = x') (hy : ι y = y') (h₁ : l₁.map ι = l₁') (h₂ : l₂.map ι = l₂')
    {ev : A y ⊗ A x ⟶ 𝟙_ C} {ev' : B y' ⊗ B x' ⟶ 𝟙_ C}
    (hev : ev = eqToHom (by rw [hA, hA, hx, hy]) ≫ ev')
    (φ₁ : 𝟙_ C ⟶ listObj A (x :: l₁)) (φ₂ : 𝟙_ C ⟶ listObj A (y :: l₂))
    (e₁ : listObj A (x :: l₁) = listObj B (x' :: l₁'))
    (e₂ : listObj A (y :: l₂) = listObj B (y' :: l₂'))
    (e : listObj A (l₁ ++ l₂) = listObj B (l₁' ++ l₂')) :
    (φ₂ ≫ contractLeg ev φ₁ ▷ listObj A l₂ ≫ (appIso A l₁ l₂).inv) ≫ eqToHom e =
      (φ₂ ≫ eqToHom e₂) ≫ contractLeg ev' (φ₁ ≫ eqToHom e₁) ▷ listObj B l₂' ≫
        (appIso B l₁' l₂').inv := by
  have key : ∀ {X X' Y Y' U U' W W' : C} (hX : X = X') (hY : Y = Y') (hU : U = U') (hW : W = W')
      (p : Y ⊗ X ⟶ 𝟙_ C) (p' : Y' ⊗ X' ⟶ 𝟙_ C) (hp : p = eqToHom (by subst hX hY; rfl) ≫ p')
      (φ : 𝟙_ C ⟶ X ⊗ U) (χ : 𝟙_ C ⟶ Y ⊗ W),
      (χ ≫ contractLeg p φ ▷ W) ≫ eqToHom (show U ⊗ W = U' ⊗ W' by rw [hU, hW]) =
        (χ ≫ eqToHom (show Y ⊗ W = Y' ⊗ W' by rw [hY, hW])) ≫
          contractLeg p' (φ ≫ eqToHom (show X ⊗ U = X' ⊗ U' by rw [hX, hU])) ▷ W' := by
    intro X X' Y Y' U U' W W' hX hY hU hW p p' hp φ χ
    subst hX hY hU hW hp
    simp
  have g₁ : listObj A l₁ = listObj B l₁' := listObj_eq_of_map hA h₁
  have g₂ : listObj A l₂ = listObj B l₂' := listObj_eq_of_map hA h₂
  have g : listObj A l₁ ⊗ listObj A l₂ = listObj B l₁' ⊗ listObj B l₂' := by rw [g₁, g₂]
  rw [appIso_inv_eq_of_map ι hA h₁ h₂ g e.symm]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have k := key (U := listObj A l₁) (U' := listObj B l₁') (W := listObj A l₂) (W' := listObj B l₂')
    (show A x = B x' by rw [hA, hx]) (show A y = B y' by rw [hA, hy])
    g₁ g₂ ev ev' hev φ₁ φ₂
  simp only [← Category.assoc]
  exact congrArg (fun z => z ≫ (appIso B l₁' l₂').inv) k

variable [RightRigidCategory C] [PivotalCategoryB C] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F}

/-- Turning a vertex to the side after a first piece of the walk moves that piece to the end. -/
theorem turnWalk_eq_turnList (A : D → C) {d d' : D} (h : M.face d = M.face d') {L₁ L₂ : List D}
    (e₁ : walk M d = L₁ ++ L₂) (e₂ : walk M d' = L₂ ++ L₁)
    (ψ : 𝟙_ C ⟶ listObj A (walk M d)) :
    turnWalk M A h ψ = turnList A L₁ L₂ e₁ e₂ ψ := by
  rcases L₂ with _ | ⟨b, L₂⟩
  · obtain rfl : d = d' := Option.some.inj
      ((head?_walk M d).symm.trans ((by rw [e₁, e₂, List.append_nil]; rfl :
        (walk M d).head? = (walk M d').head?).trans (head?_walk M d')))
    rw [turnWalk_self]
    have f₁ : walk M d = [] ++ L₁ := e₂
    have f₂ : walk M d = L₁ ++ [] := e₁
    exact ((turnList_nil A L₁ f₁ f₂ (turnList A L₁ [] e₁ e₂ ψ)).symm.trans
      (turnList_turnList A L₁ [] e₁ e₂ ψ)).symm
  · have hb : b = d' := Option.some.inj
      ((by rw [e₂]; rfl : some b = (walk M d').head?).trans (head?_walk M d'))
    subst hb
    have hlen : L₁.length + (L₂.length + 1) = minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := by
      have := congrArg List.length e₁
      rw [walk, List.length_iterate, List.length_append, List.length_cons] at this
      exact this.symm
    have hd : (⇑(M.rot⁻¹ * M.flip))^[L₁.length] d = b := by
      have := congrArg List.head? (walk_iterate M d L₁.length)
      rw [head?_walk, e₁, List.rotate_append_length_eq] at this
      exact Option.some.inj this
    have hs := List.iterate_add (⇑(M.rot⁻¹ * M.flip)) d L₁.length (L₂.length + 1)
    rw [hlen, hd] at hs
    obtain ⟨g₁, g₂⟩ := List.append_inj (hs.symm.trans e₁) (by rw [List.length_iterate])
    rw [turnWalk_eq A h hlen.symm (by omega) hd g₁ (by rw [← g₂]; congr 1; omega) e₁ e₂]

end Vertex

end TuraevViro.Excision
