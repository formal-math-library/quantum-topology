import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.GeneratorMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.LetterMap

/-!
# Grothendieck groups and maps given on generators

A map of presented 2-categories that fixes objects, letters and degrees is in particular a letter
map, so it maps the split Grothendieck groups of the completed categories of 1-arrows. If a second
map undoes it on generators, it does so on classes; in particular the first map is then injective.

## Main definitions

* `Canon.TwoPresentation.GeneratorMap.toLetterMap`: the map as a letter map.
* `Canon.TwoPresentation.GeneratorMap.k0Map`: the map of classes.

## Main statements

* `Canon.TwoPresentation.GeneratorMap.k0Map_injective`
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w w'

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace TwoPresentation

namespace GeneratorMap

variable {S : TwoPresentation.{w} k L X Γ} {T : TwoPresentation.{w'} k L X Γ}
  (F : GeneratorMap S T) {lam mu nu : X}

/-- A map given on generators as a letter map that fixes objects, letters and degrees. -/
def toLetterMap : LetterMap S T where
  obj := AddMonoidHom.id X
  letter := id
  degree := AddMonoidHom.id Γ
  obj_pathWeight x := by simp [F.pathWeight_eq]
  map := F.map
  map_mem x g := by simpa using F.map_mem x g

/-- As a letter map it maps the diagrams as before. -/
lemma toLetterMap_onDiagrams (lam : X) : F.toLetterMap.onDiagrams lam = F.onDiagrams lam := by
  refine MonoidAlgebra.algHom_ext' (FreeMonoid.hom_eq fun s => ?_) (by ext)
  show F.toLetterMap.onDiagrams lam (S.quiver.slice k s.left s.gen s.right) =
    F.onDiagrams lam (S.quiver.slice k s.left s.gen s.right)
  simp [LetterMap.onDiagrams_slice, onDiagrams_slice, toLetterMap, F.pathWeight_eq]

variable {F}

/-- As a letter map it respects the relations. -/
lemma Respects.toLetterMap (hF : F.Respects) : F.toLetterMap.Respects := fun x s t r hr => by
  rw [toLetterMap_onDiagrams]
  show F.onDiagrams x r ∈ T.relations x (s.map id) (t.map id)
  simpa using hF x s t r hr

/-- The image of a path between two objects is a path between them. -/
lemma toLetterMap_lands {v : List L} (h : lam + S.quiver.pathWeight v = mu) :
    F.toLetterMap.Lands lam mu v := by
  simpa [LetterMap.Lands, GeneratorMap.toLetterMap, ← F.pathWeight_eq] using h

variable (hF : F.Respects)

/-- The map of split Grothendieck groups. -/
def k0Map (lam mu : X) : K0 S lam mu →+ K0 T lam mu :=
  LetterMap.k0Map hF.toLetterMap lam mu

/-- The class of a path goes to the class of the same path. -/
lemma k0Map_ofPath (v : List L) (h : lam + S.quiver.pathWeight v = mu) :
    k0Map hF lam mu (K0.ofPath v h) =
      K0.ofPath v ((congrArg (lam + ·) (F.pathWeight_eq v)).symm.trans h) := by
  refine (LetterMap.k0Map_ofPath hF.toLetterMap v h (toLetterMap_lands h)).trans ?_
  congr 1
  exact List.map_id v

/-- Products of classes go to products. -/
lemma k0Map_mul (a : K0 S mu nu) (b : K0 S lam mu) :
    k0Map hF lam nu (K0.mul S lam mu nu a b) =
      K0.mul T lam mu nu (k0Map hF mu nu a) (k0Map hF lam mu b) :=
  LetterMap.k0Map_mul hF.toLetterMap (fun _ h => toLetterMap_lands h) a b

variable {G : GeneratorMap T S} (hG : G.Respects)

/-- A map that undoes another on generators undoes it on 2-arrows of shifted paths. -/
lemma onShifted_back
    (hGF : ∀ x g, S.Congr x (S.quiver.source g) (S.quiver.target g)
      (G.onDiagrams x (F.map x g)) (S.quiver.slice k [] g []))
    (M N : S.ShiftedPath lam mu) (hM : F.toLetterMap.Lands lam mu M.path)
    (hN : F.toLetterMap.Lands lam mu N.path)
    (hM' : G.toLetterMap.Lands lam mu (F.toLetterMap.mapPath M hM).path)
    (hN' : G.toLetterMap.Lands lam mu (F.toLetterMap.mapPath N hN).path) (f : M ⟶ N) :
    LetterMap.onShifted hG.toLetterMap (M := F.toLetterMap.mapPath M hM)
        (N := F.toLetterMap.mapPath N hN) hM' hN'
        (LetterMap.onShifted hF.toLetterMap hM hN f) ≍ f := by
  obtain ⟨a, ha, rfl⟩ := ShiftedPath.exists_homMk f
  have hb : G.onDiagrams lam (F.onDiagrams lam a) ∈
      S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift) :=
    G.onDiagrams_mem_homogeneous (F.onDiagrams_mem_homogeneous ha)
  have hc : S.Congr lam M.path N.path (G.onDiagrams lam (F.onDiagrams lam a)) a :=
    congr_onDiagrams_onDiagrams hGF (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ ha)
  refine HEq.trans ?_ (heq_of_eq (ShiftedPath.homMk_eq (M := M) (N := N) hb ha hc))
  refine HEq.trans (heq_of_eq ((congrArg _ (LetterMap.onShifted_homMk hF.toLetterMap hM hN a
    ha)).trans (LetterMap.onShifted_homMk hG.toLetterMap (M := F.toLetterMap.mapPath M hM)
      (N := F.toLetterMap.mapPath N hN) hM' hN' (F.toLetterMap.onDiagrams lam a)
      (F.toLetterMap.onDiagrams_mem_shifted ha)))) ?_
  have h₁ : G.toLetterMap.mapPath (F.toLetterMap.mapPath M hM) hM' = M :=
    ShiftedPath.ext' ((List.map_id _).trans (List.map_id _)) rfl
  have h₂ : G.toLetterMap.mapPath (F.toLetterMap.mapPath N hN) hN' = N :=
    ShiftedPath.ext' ((List.map_id _).trans (List.map_id _)) rfl
  refine ShiftedPath.heq_of_comp_eqToHom (e₁ := h₁) (e₂ := h₂)
    (ShiftedPath.mk_comp_eqToHom h₁ h₂ _ hb ?_)
  rw [toLetterMap_onDiagrams, toLetterMap_onDiagrams]

open scoped Classical in
/-- A map that undoes another on generators undoes it on 1-arrows. -/
def onCompletionBackIso
    (hGF : ∀ x g, S.Congr x (S.quiver.source g) (S.quiver.target g)
      (G.onDiagrams x (F.map x g)) (S.quiver.slice k [] g []))
    (A : Completion S lam mu) :
    (LetterMap.onCompletion hG.toLetterMap lam mu).obj
        ((LetterMap.onCompletion hF.toLetterMap lam mu).obj A) ≅ A :=
  Mat_.karoubiReindexEqIso
    { toFun := fun i => i.1.1
      invFun := fun i => ⟨⟨i, toLetterMap_lands (A.X.X i).weight_eq⟩,
        toLetterMap_lands (toLetterMap_lands (F := F) (A.X.X i).weight_eq)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun _ => ShiftedPath.ext' ((List.map_id _).trans (List.map_id _)) rfl)
    fun i j => onShifted_back hF hG hGF (A.X.X i.1.1) (A.X.X j.1.1) i.1.2 j.1.2 i.2 j.2 _

include hG in
/-- A map which another undoes on generators is injective on classes. -/
lemma k0Map_injective
    (hGF : ∀ x g, S.Congr x (S.quiver.source g) (S.quiver.target g)
      (G.onDiagrams x (F.map x g)) (S.quiver.slice k [] g [])) :
    Function.Injective (k0Map hF lam mu) := by
  refine Function.LeftInverse.injective (g := k0Map hG lam mu) fun a => ?_
  refine DFunLike.congr_fun (f := (k0Map hG lam mu).comp (k0Map hF lam mu))
    (g := AddMonoidHom.id _) (SplitK0.hom_ext fun A => ?_) a
  show k0Map hG lam mu (k0Map hF lam mu (K0.of A)) = K0.of A
  exact (congrArg _ (LetterMap.k0Map_of hF.toLetterMap A)).trans
    ((LetterMap.k0Map_of hG.toLetterMap _).trans
      (SplitK0.of_eq_of_iso (onCompletionBackIso hF hG hGF A)))

section Graded

variable {S₀ : TwoPresentation.{w} k L X ℤ} {T₀ : TwoPresentation.{w'} k L X ℤ}
  {F₀ : GeneratorMap S₀ T₀}

/-- Between presentations graded by the integers the map is linear over Laurent polynomials. -/
lemma k0Map_smul (hF₀ : F₀.Respects) (c : LaurentPolynomial ℤ) (a : K0 S₀ lam mu) :
    k0Map hF₀ lam mu (c • a) = c • k0Map hF₀ lam mu a :=
  K0.map_smul_of_map_T_one (k0Map hF₀ lam mu)
    (fun x => LetterMap.k0Map_T_smul hF₀.toLetterMap 1 x) c a

end Graded

end GeneratorMap

end TwoPresentation

end Canon

end
