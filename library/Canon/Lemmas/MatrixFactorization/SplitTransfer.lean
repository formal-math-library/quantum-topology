import Canon.Lemmas.MatrixFactorization.Cancellation

/-!
# Homotopy equivalences of split complexes from matrices

A splitting of a cochain complex presents its differential as a matrix of maps between finitely
many summands.  A homotopy equivalence between two split complexes is then given by four
matrices of maps between the summands, subject to the matrix forms of the usual identities
(`Splitting.nonempty_homotopyEquiv_of_mat`).

Often the summands and the entries of the differentials are the images, under a functor `Φ`, of
objects and maps of a category in which computations are easier: a *model* of the split
complex.  The four matrices and their identities may then be given between the models
(`Splitting.Model.nonempty_homotopyEquiv`).

## Main definitions

* `MatrixFactorization.Splitting.Model`: a model of a split complex through a functor.

## Main results

* `MatrixFactorization.Splitting.nonempty_homotopyEquiv_of_mat`: a homotopy equivalence from
  matrices between the summands.
* `MatrixFactorization.Splitting.Model.nonempty_homotopyEquiv`: a homotopy equivalence from
  matrices between models.
-/

open CategoryTheory

universe v u

namespace MatrixFactorization

namespace Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : CochainComplex C ℤ} {T K : Type}
  [Fintype T] [Fintype K] (S : Splitting X T) (S' : Splitting Y K)

/-- **A homotopy equivalence of split complexes from matrices.**  Let `F`, `G` be matrices of
degree `0` between the summands of two split complexes and `H`, `H'` matrices of degree `-1`,
such that `F` and `G` intertwine the matrices `D`, `D'` of the differentials and
`F G = 1 + D H + H D`, `G F = 1 + D' H' + H' D'`.  Then the two complexes are homotopy
equivalent. -/
theorem nonempty_homotopyEquiv_of_mat (F : ∀ t k, S.obj t ⟶ S'.obj k)
    (G : ∀ k t, S'.obj k ⟶ S.obj t) (H : ∀ t t', S.obj t ⟶ S.obj t')
    (H' : ∀ k k', S'.obj k ⟶ S'.obj k') (hF : S.IsHomogeneous S' F 0)
    (hG : S'.IsHomogeneous S G 0) (hH : S.IsHomogeneous S H (-1))
    (hH' : S'.IsHomogeneous S' H' (-1))
    (hFd : ∀ t k, ∑ t', S.mat t t' ≫ F t' k = ∑ k', F t k' ≫ S'.mat k' k)
    (hGd : ∀ k t, ∑ k', S'.mat k k' ≫ G k' t = ∑ t', G k t' ≫ S.mat t' t)
    (hFG : ∀ t t', ∑ k, F t k ≫ G k t' =
      S.delta t t' + ∑ t'', S.mat t t'' ≫ H t'' t' + ∑ t'', H t t'' ≫ S.mat t'' t')
    (hGF : ∀ k k', ∑ t, G k t ≫ F t k' =
      S'.delta k k' + ∑ k'', S'.mat k k'' ≫ H' k'' k' + ∑ k'', H' k k'' ≫ S'.mat k'' k') :
    Nonempty (HomotopyEquiv X Y) := by
  refine ⟨⟨homOfMat F hF hFd, homOfMat G hG hGd,
    homotopyOfMat _ _ H hH fun j => ?_, homotopyOfMat _ _ H' hH' fun j => ?_⟩⟩
  · show S.ofMat S' F j j ≫ S'.ofMat S G j j = _
    rw [hF.ofMat_comp_ofMat S G (by omega : j = j + 0) j]
    have e : (fun t l => ∑ k, F t k ≫ G k l) = fun t t' =>
        (∑ t'', S.mat t t'' ≫ H t'' t' + ∑ t'', H t t'' ≫ S.mat t'' t') + S.delta t t' := by
      funext t t'
      rw [hFG]
      abel
    rw [e, ofMat_add, ofMat_add, ← S.id_eq_ofMat j]
    rfl
  · show S'.ofMat S G j j ≫ S.ofMat S' F j j = _
    rw [hG.ofMat_comp_ofMat S' F (by omega : j = j + 0) j]
    have e : (fun k l => ∑ t, G k t ≫ F t l) = fun k k' =>
        (∑ k'', S'.mat k k'' ≫ H' k'' k' + ∑ k'', H' k k'' ≫ S'.mat k'' k') + S'.delta k k' := by
      funext k k'
      rw [hGF]
      abel
    rw [e, ofMat_add, ofMat_add, ← S'.id_eq_ofMat j]
    rfl

end Splitting

section Delta

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] {T : Type}

open Classical in
/-- The identity of a member of a family of objects, or zero between two different members. -/
noncomputable def familyDelta (a : T → 𝒜) (t t' : T) : a t ⟶ a t' :=
  if h : t = t' then eqToHom (congrArg a h) else 0

/-- The comparison map of a member of a family with itself is the identity. -/
@[simp]
theorem familyDelta_self (a : T → 𝒜) (t : T) : familyDelta a t t = 𝟙 (a t) := by
  rw [familyDelta, dif_pos rfl, eqToHom_refl]

/-- The comparison map between two different members of a family is zero. -/
theorem familyDelta_of_ne (a : T → 𝒜) {t t' : T} (h : t ≠ t') : familyDelta a t t' = 0 := by
  rw [familyDelta, dif_neg h]

end Delta

namespace Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] {𝒜 : Type*} [Category 𝒜]

/-- A model of a split complex `X` through a functor `Φ : 𝒜 ⥤ C`: objects of `𝒜` whose images
are isomorphic to the summands, and maps between them whose images are, under these
isomorphisms, the matrix entries of the differential. -/
structure Model {X : CochainComplex C ℤ} {T : Type} [Fintype T] (S : Splitting X T)
    (Φ : 𝒜 ⥤ C) where
  /-- the objects modelling the summands -/
  obj : T → 𝒜
  /-- the maps modelling the matrix entries of the differential -/
  D : ∀ t t', obj t ⟶ obj t'
  /-- the identification of a summand with the image of its model -/
  iso : ∀ t, S.obj t ≅ Φ.obj (obj t)
  /-- the matrix of the differential is the image of `D` -/
  iso_mat : ∀ t t', S.mat t t' ≫ (iso t').hom = (iso t).hom ≫ Φ.map (D t t')

namespace Model

variable {X Y : CochainComplex C ℤ} {T K : Type} [Fintype T] [Fintype K] {S : Splitting X T}
  {S' : Splitting Y K} {Φ : 𝒜 ⥤ C}

/-- The compatibility of a model with the matrix of the differential, with the inverses of the
identifications. -/
theorem inv_mat (m : S.Model Φ) (t t' : T) :
    (m.iso t).inv ≫ S.mat t t' = Φ.map (m.D t t') ≫ (m.iso t').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← m.iso_mat, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Under the identifications of a model, the identity matrix is the image of the identity
matrix. -/
theorem iso_delta [Preadditive 𝒜] [Φ.Additive] (m : S.Model Φ) (t t' : T) :
    (m.iso t).hom ≫ Φ.map (familyDelta m.obj t t') ≫ (m.iso t').inv = S.delta t t' := by
  by_cases h : t = t'
  · subst h
    rw [familyDelta_self, Φ.map_id, Category.id_comp, Iso.hom_inv_id, S.delta_self]
  · rw [familyDelta_of_ne _ h, Φ.map_zero, Limits.zero_comp, Limits.comp_zero,
      S.delta_of_ne h]

/-- **Transfer of a homotopy equivalence through models.**  Let two split complexes be modelled
through an additive functor `Φ`, and let `F`, `G` (of degree `0`) and `H`, `H'` (of degree `-1`)
be matrices of maps between the models such that, with the models `D`, `D'` of the
differentials, `D F = F D'`, `D' G = G D`, `F G = 1 + D H + H D` and `G F = 1 + D' H' + H' D'`.
Then the two complexes are homotopy equivalent. -/
theorem nonempty_homotopyEquiv [Preadditive 𝒜] [Φ.Additive] (m : S.Model Φ) (m' : S'.Model Φ)
    (F : ∀ t k, m.obj t ⟶ m'.obj k) (G : ∀ k t, m'.obj k ⟶ m.obj t)
    (H : ∀ t t', m.obj t ⟶ m.obj t') (H' : ∀ k k', m'.obj k ⟶ m'.obj k')
    (hF : ∀ t k, S'.deg k ≠ S.deg t + 0 → F t k = 0)
    (hG : ∀ k t, S.deg t ≠ S'.deg k + 0 → G k t = 0)
    (hH : ∀ t t', S.deg t' ≠ S.deg t + -1 → H t t' = 0)
    (hH' : ∀ k k', S'.deg k' ≠ S'.deg k + -1 → H' k k' = 0)
    (hFd : ∀ t k, ∑ t', m.D t t' ≫ F t' k = ∑ k', F t k' ≫ m'.D k' k)
    (hGd : ∀ k t, ∑ k', m'.D k k' ≫ G k' t = ∑ t', G k t' ≫ m.D t' t)
    (hFG : ∀ t t', ∑ k, F t k ≫ G k t' =
      familyDelta m.obj t t' + ∑ t'', m.D t t'' ≫ H t'' t' + ∑ t'', H t t'' ≫ m.D t'' t')
    (hGF : ∀ k k', ∑ t, G k t ≫ F t k' =
      familyDelta m'.obj k k' + ∑ k'', m'.D k k'' ≫ H' k'' k' +
        ∑ k'', H' k k'' ≫ m'.D k'' k') :
    Nonempty (HomotopyEquiv X Y) := by
  refine S.nonempty_homotopyEquiv_of_mat S'
    (fun t k => (m.iso t).hom ≫ Φ.map (F t k) ≫ (m'.iso k).inv)
    (fun k t => (m'.iso k).hom ≫ Φ.map (G k t) ≫ (m.iso t).inv)
    (fun t t' => (m.iso t).hom ≫ Φ.map (H t t') ≫ (m.iso t').inv)
    (fun k k' => (m'.iso k).hom ≫ Φ.map (H' k k') ≫ (m'.iso k').inv)
    (fun t k h => by
      show _ ≫ Φ.map (F t k) ≫ _ = 0
      rw [hF t k h, Φ.map_zero, Limits.zero_comp, Limits.comp_zero])
    (fun k t h => by
      show _ ≫ Φ.map (G k t) ≫ _ = 0
      rw [hG k t h, Φ.map_zero, Limits.zero_comp, Limits.comp_zero])
    (fun t t' h => by
      show _ ≫ Φ.map (H t t') ≫ _ = 0
      rw [hH t t' h, Φ.map_zero, Limits.zero_comp, Limits.comp_zero])
    (fun k k' h => by
      show _ ≫ Φ.map (H' k k') ≫ _ = 0
      rw [hH' k k' h, Φ.map_zero, Limits.zero_comp, Limits.comp_zero])
    (fun t k => ?_) (fun k t => ?_) (fun t t' => ?_) (fun k k' => ?_)
  · have e1 : ∀ t', S.mat t t' ≫ (m.iso t').hom ≫ Φ.map (F t' k) ≫ (m'.iso k).inv =
        (m.iso t).hom ≫ Φ.map (m.D t t' ≫ F t' k) ≫ (m'.iso k).inv := fun t' => by
      rw [← Category.assoc, m.iso_mat, Category.assoc, Φ.map_comp, Category.assoc]
    have e2 : ∀ k', ((m.iso t).hom ≫ Φ.map (F t k') ≫ (m'.iso k').inv) ≫ S'.mat k' k =
        (m.iso t).hom ≫ Φ.map (F t k' ≫ m'.D k' k) ≫ (m'.iso k).inv := fun k' => by
      rw [Category.assoc, Category.assoc, m'.inv_mat, Φ.map_comp, Category.assoc]
    simp only [e1, e2]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← Preadditive.sum_comp, ← Φ.map_sum, ← Φ.map_sum, hFd]
  · have e1 : ∀ k', S'.mat k k' ≫ (m'.iso k').hom ≫ Φ.map (G k' t) ≫ (m.iso t).inv =
        (m'.iso k).hom ≫ Φ.map (m'.D k k' ≫ G k' t) ≫ (m.iso t).inv := fun k' => by
      rw [← Category.assoc, m'.iso_mat, Category.assoc, Φ.map_comp, Category.assoc]
    have e2 : ∀ t', ((m'.iso k).hom ≫ Φ.map (G k t') ≫ (m.iso t').inv) ≫ S.mat t' t =
        (m'.iso k).hom ≫ Φ.map (G k t' ≫ m.D t' t) ≫ (m.iso t).inv := fun t' => by
      rw [Category.assoc, Category.assoc, m.inv_mat, Φ.map_comp, Category.assoc]
    simp only [e1, e2]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← Preadditive.sum_comp, ← Φ.map_sum, ← Φ.map_sum, hGd]
  · have e0 : ∀ k, ((m.iso t).hom ≫ Φ.map (F t k) ≫ (m'.iso k).inv) ≫
        (m'.iso k).hom ≫ Φ.map (G k t') ≫ (m.iso t').inv =
        (m.iso t).hom ≫ Φ.map (F t k ≫ G k t') ≫ (m.iso t').inv := fun k => by
      rw [Φ.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have e1 : ∀ t'', S.mat t t'' ≫ (m.iso t'').hom ≫ Φ.map (H t'' t') ≫ (m.iso t').inv =
        (m.iso t).hom ≫ Φ.map (m.D t t'' ≫ H t'' t') ≫ (m.iso t').inv := fun t'' => by
      rw [← Category.assoc, m.iso_mat, Category.assoc, Φ.map_comp, Category.assoc]
    have e2 : ∀ t'', ((m.iso t).hom ≫ Φ.map (H t t'') ≫ (m.iso t'').inv) ≫ S.mat t'' t' =
        (m.iso t).hom ≫ Φ.map (H t t'' ≫ m.D t'' t') ≫ (m.iso t').inv := fun t'' => by
      rw [Category.assoc, Category.assoc, m.inv_mat, Φ.map_comp, Category.assoc]
    simp only [e0, e1, e2]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, ← Preadditive.sum_comp, ← Preadditive.sum_comp, ← Φ.map_sum,
      ← Φ.map_sum, ← Φ.map_sum, hFG, ← m.iso_delta t t', Φ.map_add, Φ.map_add]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
  · have e0 : ∀ t, ((m'.iso k).hom ≫ Φ.map (G k t) ≫ (m.iso t).inv) ≫
        (m.iso t).hom ≫ Φ.map (F t k') ≫ (m'.iso k').inv =
        (m'.iso k).hom ≫ Φ.map (G k t ≫ F t k') ≫ (m'.iso k').inv := fun t => by
      rw [Φ.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have e1 : ∀ k'', S'.mat k k'' ≫ (m'.iso k'').hom ≫ Φ.map (H' k'' k') ≫ (m'.iso k').inv =
        (m'.iso k).hom ≫ Φ.map (m'.D k k'' ≫ H' k'' k') ≫ (m'.iso k').inv := fun k'' => by
      rw [← Category.assoc, m'.iso_mat, Category.assoc, Φ.map_comp, Category.assoc]
    have e2 : ∀ k'', ((m'.iso k).hom ≫ Φ.map (H' k k'') ≫ (m'.iso k'').inv) ≫ S'.mat k'' k' =
        (m'.iso k).hom ≫ Φ.map (H' k k'' ≫ m'.D k'' k') ≫ (m'.iso k').inv := fun k'' => by
      rw [Category.assoc, Category.assoc, m'.inv_mat, Φ.map_comp, Category.assoc]
    simp only [e0, e1, e2]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, ← Preadditive.sum_comp, ← Preadditive.sum_comp, ← Φ.map_sum,
      ← Φ.map_sum, ← Φ.map_sum, hGF, ← m'.iso_delta k k', Φ.map_add, Φ.map_add]
    simp only [Preadditive.add_comp, Preadditive.comp_add]

end Model

end Splitting

end MatrixFactorization
