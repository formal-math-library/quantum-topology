import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SegalProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Restrictions

/-!
# Products over the vertices along lines of indices

Along a line on which the entry in a direction is fixed, the products over the vertices in that
direction are a fixed finite product; along a line in that direction they are determined by their
vertices. So they are Segal spaces when the lines of the diagram are.
-/

open CategoryTheory Simplicial Opposite Limits

universe u

namespace Canon

namespace MultiSimplicialSpace

variable {n : ℕ} {i l : Fin n}

/-- Resetting an entry in another direction commutes with a line. -/
theorem directionFunctor_comp_reset (h : l ≠ i) (v : MultiSimplex n) :
    directionFunctor l v ⋙ MultiSimplex.reset i =
      directionFunctor l ((MultiSimplex.reset i).obj v) := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  rw [Functor.assoc, MultiSimplex.reset, Functor.pi'_eval, Functor.pi'_eval]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, if_neg h.symm]
    exact congrArg ((Functor.const SimplexCategory).obj) (MultiSimplex.reset_obj_self j v).symm
  · rw [if_neg hji, Functor.pi'_eval]
    by_cases hjl : j = l
    · rw [if_pos hjl, if_pos hjl]
    · rw [if_neg hjl, if_neg hjl, MultiSimplex.reset_obj_of_ne i hji]

/-- Resetting the entry of the direction of a line makes it constant. -/
theorem directionFunctor_comp_reset_self (v : MultiSimplex n) :
    directionFunctor i v ⋙ MultiSimplex.reset i =
      (Functor.const SimplexCategory).obj ((MultiSimplex.reset i).obj v) := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  rw [Functor.assoc, MultiSimplex.reset, Functor.pi'_eval]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl]
    exact congrArg ((Functor.const SimplexCategory).obj) (MultiSimplex.reset_obj_self j v).symm
  · rw [if_neg hji, Functor.pi'_eval, if_neg hji]
    exact congrArg ((Functor.const SimplexCategory).obj)
      (MultiSimplex.reset_obj_of_ne i hji v).symm

theorem zeroAboveFunctor_comp_eval {j : Fin n} :
    zeroAboveFunctor i ⋙ Pi.eval (fun _ : Fin n ↦ SimplexCategory) j =
      if i < j then (Functor.const (MultiSimplex n)).obj ⦋0⦌
      else Pi.eval (fun _ : Fin n ↦ SimplexCategory) j := by
  by_cases h : i < j
  · rw [if_pos h]
    exact CategoryTheory.Functor.ext (fun x ↦ if_pos h) fun x y u ↦ by
      change zeroAboveMap i u j = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
      rw [zeroAboveMap, dif_pos h, Category.id_comp]
      exact (eqToHom_trans _ _).symm
  · rw [if_neg h]
    exact CategoryTheory.Functor.ext (fun x ↦ if_neg h) fun x y u ↦ dif_neg h

/-- Setting the entries above `i` to zero commutes with a line in a direction up to `i`. -/
theorem directionFunctor_comp_zeroAbove (h : ¬i < l) (v : MultiSimplex n) :
    directionFunctor l v ⋙ zeroAboveFunctor i = directionFunctor l (zeroAbove i v) := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  rw [Functor.assoc, zeroAboveFunctor_comp_eval, Functor.pi'_eval]
  by_cases hji : i < j
  · rw [if_pos hji, if_neg (show j ≠ l from fun e ↦ h (e ▸ hji))]
    exact congrArg ((Functor.const SimplexCategory).obj) (if_pos hji).symm
  · rw [if_neg hji, Functor.pi'_eval]
    by_cases hjl : j = l
    · rw [if_pos hjl, if_pos hjl]
    · rw [if_neg hjl, if_neg hjl]
      exact congrArg ((Functor.const SimplexCategory).obj) (if_neg hji).symm

/-- Setting the entries above `i` to zero makes a line in a direction above `i` constant. -/
theorem directionFunctor_comp_zeroAbove_of_lt (h : i < l) (v : MultiSimplex n) :
    directionFunctor l v ⋙ zeroAboveFunctor i =
      (Functor.const SimplexCategory).obj (zeroAbove i v) := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  rw [Functor.assoc, zeroAboveFunctor_comp_eval]
  by_cases hji : i < j
  · rw [if_pos hji]
    exact congrArg ((Functor.const SimplexCategory).obj) (if_pos hji).symm
  · rw [if_neg hji, Functor.pi'_eval, if_neg (show j ≠ l from fun e ↦ hji (e ▸ h))]
    exact congrArg ((Functor.const SimplexCategory).obj) (if_neg hji).symm

end MultiSimplicialSpace

namespace vertexProducts

open MultiSimplicialSpace

variable {D : Type} [SmallCategory D] {n : ℕ} {i : Fin n}

/-- The levels of a product over the vertices of Kan complexes are Kan complexes. -/
theorem kanComplex_obj {A : Vanishing D i ⥤ SSet.{u}} (hA : ∀ k, SSet.KanComplex (A.obj k))
    (x : D × (MultiSimplex n)ᵒᵖ) : SSet.KanComplex ((obj A).obj x) :=
  kanComplex_pi fun _ ↦ hA _

theorem toOrderHom_eqToHom {x y : SimplexCategory} (h : x = y) (t : Fin (x.len + 1)) :
    ((eqToHom h : x ⟶ y).toOrderHom t : ℕ) = t := by
  subst h
  rfl

/-- Along a line on which the entry in the direction is fixed, the products over the vertices form
a Segal space when the diagram at the reset line does. -/
theorem isSegalSpace_line_of_fixed {A : Vanishing D i ⥤ SSet.{u}}
    (hK : ∀ k, SSet.KanComplex (A.obj k))
    (L : SimplexCategoryᵒᵖ ⥤ D × (MultiSimplex n)ᵒᵖ) {c : SimplexCategory}
    (hc : ∀ a, (L.obj a).2.unop i = c)
    (hmap : ∀ {a b} (f : a ⟶ b), (L.map f).2.unop i = eqToHom ((hc b).trans (hc a).symm))
    (hA : SimplicialSpace.IsSegalSpace (L ⋙ retraction D i ⋙ A)) :
    SimplicialSpace.IsSegalSpace (L ⋙ obj A) := by
  let F : Fin (c.len + 1) → SimplicialSpace.{u} := fun _ ↦ L ⋙ retraction D i ⋙ A
  let r (a) (q : Fin (c.len + 1)) : Fin (((L.obj a).2.unop i).len + 1) :=
    Fin.cast (by rw [hc a]) q
  have hr : ∀ {a b} (f : a ⟶ b) (q : Fin (c.len + 1)),
      ((L.map f).2.unop i).toOrderHom (r b q) = r a q := fun {a b} f q ↦ by
    rw [hmap f]
    exact Fin.ext (toOrderHom_eqToHom _ _)
  let P : L ⋙ obj A ⟶ ∏ᶜ F := Pi.lift fun q ↦
    { app := fun a ↦ proj A (L.obj a) (r a q)
      naturality := fun a b f ↦ by
        change (obj A).map (L.map f) ≫ _ = _ ≫ A.map _
        rw [map_proj, hr] }
  have : ∀ a, IsIso (P.app a) := fun a ↦ by
    let K (q : Fin (c.len + 1)) : SSet.{u} := (F q).obj a
    let G : (obj A).obj (L.obj a) ⟶ ∏ᶜ K := Pi.lift fun q ↦ proj A (L.obj a) (r a q)
    have e : P.app a ≫ (piObjIso F a).hom = G :=
      Pi.hom_ext _ _ fun q ↦ by
        rw [Category.assoc, piObjIso_hom_comp_π]
        exact (NatTrans.congr_app (Pi.lift_π _ q) a).trans
          (Pi.lift_π (f := K) (fun q ↦ proj A (L.obj a) (r a q)) q).symm
    let G' : ∏ᶜ K ⟶ (obj A).obj (L.obj a) :=
      lift A (L.obj a) fun t ↦ Pi.π K (Fin.cast (by rw [hc a]) t)
    have hG : ∀ q, G ≫ Pi.π K q = proj A (L.obj a) (r a q) := fun q ↦ Pi.lift_π _ q
    have : IsIso G :=
      ⟨G', hom_ext fun t ↦ by
          rw [Category.assoc, lift_proj, hG, Category.id_comp]
          rfl,
        Pi.hom_ext _ _ fun q ↦ by
          rw [Category.assoc, hG, lift_proj, Category.id_comp]
          rfl⟩
    have : IsIso (P.app a ≫ (piObjIso F a).hom) := e ▸ this
    exact IsIso.of_isIso_comp_right _ (piObjIso F a).hom
  have := NatIso.isIso_of_isIso_app P
  exact (SimplicialSpace.isSegalSpace_pi fun _ ↦ hA).of_levelwise (F := inv P)
    (fun a ↦ IsWeakEquivalence.of_isIso _) fun _ ↦ kanComplex_obj hK _

/-- Along a line in the direction of the products, they form a Segal space. -/
theorem isSegalSpace_line_self {A : Vanishing D i ⥤ SSet.{u}}
    (hA : ∀ k, SSet.KanComplex (A.obj k)) (d : D) (v : MultiSimplex n) :
    SimplicialSpace.IsSegalSpace ((directionFunctor i v).op ⋙ Prod.sectR d _ ⋙ obj A) := by
  let L := (directionFunctor i v).op ⋙ Prod.sectR d (MultiSimplex n)ᵒᵖ
  refine SimplicialSpace.isSegalSpace_of_isIso_vertices (kanComplex_obj hA _) fun a ↦ ?_
  let z : Fin ((((L.obj (op ⦋0⦌)).2.unop i).len + 1)) := 0
  have : IsIso (proj A (L.obj (op ⦋0⦌)) z) := by
    have : Subsingleton (Fin ((((L.obj (op ⦋0⦌)).2.unop i).len + 1))) := by
      change Subsingleton (Fin (((directionFunctor i v).obj ⦋0⦌ i).len + 1))
      rw [directionFunctor_obj_self]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨lift A _ fun _ ↦ 𝟙 _, hom_ext fun t ↦ by
      obtain rfl := Subsingleton.elim t z
      rw [Category.assoc, lift_proj, Category.comp_id, Category.id_comp], lift_proj _ _ _ _⟩
  let f (q : Fin (a.len + 1)) : op a ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ a q).op
  have hiso : ∀ q, IsIso ((retraction D i).map (L.map (f q))) := fun q ↦ by
    have h : IsIso ((directionFunctor i v ⋙ MultiSimplex.reset i).map (f q).unop) := by
      rw [Functor.congr_hom (directionFunctor_comp_reset_self v) (f q).unop]
      change IsIso (_ ≫ 𝟙 _ ≫ _)
      infer_instance
    have : IsIso ((incl D i).map ((retraction D i).map (L.map (f q)))) := by
      change IsIso
        (Prod.mkHom (𝟙 d) ((directionFunctor i v ⋙ MultiSimplex.reset i).map (f q).unop).op)
      exact (isIso_prod_iff (f := Prod.mkHom (𝟙 d) _)).2 ⟨inferInstance, inferInstance⟩
    exact isIso_of_fully_faithful (incl D i) _
  let idx (q : Fin (a.len + 1)) : Fin (((L.obj (op a)).2.unop i).len + 1) :=
    ((L.map (f q)).2.unop i).toOrderHom z
  have hidx : ∀ q, (idx q : ℕ) = q := fun q ↦ by
    change (((directionFunctor i v).map (SimplexCategory.const ⦋0⦌ a q) i).toOrderHom z : ℕ) = q
    rw [directionFunctor_map_self]
    exact (toOrderHom_eqToHom (directionFunctor_obj_self (i := i) (k := v) a).symm _).trans rfl
  have bij : Function.Bijective idx := by
    have hl : ((L.obj (op a)).2.unop i).len = a.len :=
      congrArg SimplexCategory.len (directionFunctor_obj_self a)
    exact ⟨fun q q' h ↦ Fin.ext ((hidx q).symm.trans ((congrArg Fin.val h).trans (hidx q'))),
      fun t ↦ ⟨⟨t, by omega⟩, Fin.ext (hidx _)⟩⟩
  choose q hq using bij.2
  have hqi : ∀ r, q (idx r) = r := fun r ↦ bij.1 (hq _)
  let K (_ : Fin (a.len + 1)) : SSet.{u} := (obj A).obj (L.obj (op ⦋0⦌))
  let G : (obj A).obj (L.obj (op a)) ⟶ ∏ᶜ K := Pi.lift fun q ↦ (obj A).map (L.map (f q))
  have e : ∀ r, G ≫ Pi.π K r ≫ proj A (L.obj (op ⦋0⦌)) z =
      proj A (L.obj (op a)) (idx r) ≫ A.map ((retraction D i).map (L.map (f r))) :=
    fun r ↦ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Pi.lift_π _ r))).trans
      (map_proj A _ z)
  let G' : ∏ᶜ K ⟶ (obj A).obj (L.obj (op a)) := lift A (L.obj (op a)) fun t ↦
    have := hiso (q t)
    Pi.π K (q t) ≫ proj A (L.obj (op ⦋0⦌)) z ≫ inv (A.map ((retraction D i).map (L.map (f (q t)))))
  change IsIso G
  refine ⟨G', hom_ext fun t ↦ ?_, Pi.hom_ext _ _ fun r ↦ ?_⟩
  · have := hiso (q t)
    rw [Category.assoc, lift_proj, reassoc_of% (e (q t)), IsIso.hom_inv_id, Category.comp_id,
      Category.id_comp, hq t]
  · rw [← cancel_mono (proj A (L.obj (op ⦋0⦌)) z), Category.id_comp, Category.assoc,
      Category.assoc, e, lift_proj_assoc]
    have := hqi r
    revert this
    generalize q (idx r) = r'
    rintro rfl
    simp

end vertexProducts

end Canon
