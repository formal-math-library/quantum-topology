import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Natural
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Permutation
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KobPlanarAlgebra
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Coherence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LocalMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ReindexedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Reindexing

/-!
# The map to a cut diagram from any complexes at its holes

Maps from any complexes into the brackets of the pieces of a cut give a map from the complex of
the operation into that of the diagram, up to homotopy and sign. It is natural, is carried by the
maps of cuts, and is the same along a refined cut or one with the holes in another order.

## Main definitions

* `Canon.BarNatan.Cut.formalHom`.
-/

noncomputable section

namespace Canon

open CategoryTheory BarNatan

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}

namespace BarNatan.Cut

variable {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : VirtualTangleDiagram 0}
  {K K' : ∀ i, Kob ℤ (k i)} {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (c : Cut A T D) (c' : Cut A T' D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- The map into the diagram from maps into its pieces. -/
def formalHom (e : ∀ i, (K i).obj ⟶ (T i).bracket ℤ (hT i)) :
    (toKobUpToSign ℤ).obj (A.kobOp K).obj ⟶ (toKobUpToSign ℤ).obj (D.bracket ℤ hD) :=
  have := fun i => (K i).property
  have := fun i => (kobBracket (R := ℤ) (T i) (hT i)).property
  (toKobUpToSign ℤ).map ((A.cobFunctor ℤ).tensorMap e ≫ (c.iso hT hD ℤ).hom)

/-- Maps before those into the pieces go before the map. -/
theorem map_comp_formalHom (u : ∀ i, K i ⟶ K' i)
    (e : ∀ i, (K' i).obj ⟶ (T i).bracket ℤ (hT i)) :
    (toKobUpToSign ℤ).map ((A.cobFunctor ℤ).tensorMap fun i => (u i).hom) ≫ c.formalHom hD e =
      c.formalHom hD fun i => (u i).hom ≫ e i := by
  have := fun i => (K i).property
  have := fun i => (K' i).property
  have := fun i => (kobBracket ℤ (T i) (hT i)).property
  refine ((toKobUpToSign ℤ).map_comp _ _).symm.trans (congrArg _ ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Functor.tensorMap_comp (A.cobFunctor ℤ) _ _).symm)

/-- Maps of pieces go along. -/
theorem formalHom_comp_map (e : ∀ i, (K i).obj ⟶ (T i).bracket ℤ (hT i))
    (f : ∀ i, (T i).bracket ℤ (hT i) ⟶ (T' i).bracket ℤ (hT' i)) :
    c.formalHom hD e ≫ (toKobUpToSign ℤ).map (c.map c' hD hD' f) =
      c'.formalHom hD' fun i => e i ≫ f i := by
  have := fun i => (K i).property
  have := fun i => (kobBracket ℤ (T i) (hT i)).property
  have := fun i => (kobBracket ℤ (T' i) (hT' i)).property
  refine ((toKobUpToSign ℤ).map_comp _ _).symm.trans (congrArg _ ?_)
  refine Eq.trans ?_ (congrArg (· ≫ _) (Functor.tensorMap_comp (A.cobFunctor ℤ) e f).symm)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans (Category.assoc _ _ _).symm)

/-- It depends on the maps up to homotopy and sign. -/
theorem formalHom_congr {e e' : ∀ i, (K i).obj ⟶ (T i).bracket ℤ (hT i)}
    (h : ∀ i, Nonempty (Homotopy (e i) (e' i)) ∨ Nonempty (Homotopy (e i) (-e' i))) :
    c.formalHom (K := K) hD e = c.formalHom (K := K) hD e' := by
  classical
  have := fun i => (K i).property
  have := fun i => (kobBracket ℤ (T i) (hT i)).property
  suffices ∀ s : Finset (Fin d), c.formalHom (K := K) hD e =
      c.formalHom (K := K) hD fun j => if j ∈ s then e' j else e j by simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [ih]
    let u := fun j => if j ∈ t then e' j else e j
    have hu : u = Function.update u a (e a) := funext fun j => by
      rcases eq_or_ne j a with rfl | hj <;> [simp [u, ha]; simp [u, hj]]
    rw [show (fun j => if j ∈ insert a t then e' j else e j) = Function.update u a (e' a) from
      funext fun j => by rcases eq_or_ne j a with rfl | hj <;> [simp [u]; simp [u, hj]]]
    show c.formalHom (K := K) hD u = _
    rw [hu]
    simp only [Function.update_idem]
    let F : ((K a).obj ⟶ (T a).bracket ℤ (hT a)) →+ _ := AddMonoidHom.mk'
      (fun w => (A.cobFunctor ℤ).tensorMap (Function.update u a w) ≫ (c.iso hT hD ℤ).hom)
      fun w w' => by simp only [tensorMap_update_add, Preadditive.add_comp]
    have hcongr : ∀ w w', Homotopy w w' → Nonempty (Homotopy (F w) (F w')) := fun w w' hw => by
      refine ⟨(Functor.nonempty_homotopy_tensorMap _ _ _ fun j => ?_).some.compRight _⟩
      exact if hj : j = a then by subst hj; simpa using hw else Homotopy.ofEq (by simp [hj])
    exact toKobUpToSign_map_eq ((h a).imp (fun ⟨h₁⟩ => hcongr _ _ h₁) fun ⟨h₁⟩ =>
      ⟨(hcongr _ _ h₁).some.trans (Homotopy.ofEq (F.map_neg _))⟩)

section Refinement

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {E : ∀ i, ArcCode (k' i) (k i)}
  {S : ∀ i j, VirtualTangleDiagram (k' i j)} {hS : ∀ i j, (S i j).IsPlanar}
  {cA : Cut A T D} {cE : ∀ i, Cut (E i) (S i) (T i)} {cC : Cut (A.comp E) (flatPieces S) D}

/-- Through a refinement it is the map of the refined cut. -/
theorem IsRefinement.formalHom_eq (h : IsRefinement cA cE cC) (K : ∀ i j, Kob ℤ (k' i j))
    (e : ∀ i j, (K i j).obj ⟶ (S i j).bracket ℤ (hS i j)) :
    (toKobUpToSign ℤ).map (Functor.tensorComplexSubstitution (F := A.cobFunctor ℤ)
        (G := fun i => (E i).cobFunctor ℤ) (fun i j => (K i j).obj) (A.compFunctorIso E ℤ)).hom ≫
      cA.formalHom (hT := hT) (K := fun i => (E i).kobOp (K i)) hD (fun i =>
        haveI := fun j => (kobBracket (R := ℤ) (S i j) (hS i j)).property
        ((E i).cobFunctor ℤ).tensorMap (e i) ≫ ((cE i).iso (hS i) (hT i) ℤ).hom) =
      cC.formalHom (K := fun p => K (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
        (hT := fun p => hS (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) hD
        fun p => e (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 := by
  have := fun i j => (kobBracket (R := ℤ) (S i j) (hS i j)).property
  have := fun i j => (K i j).property
  refine ((toKobUpToSign ℤ).map_comp _ _).symm.trans (toKobUpToSign_map_eq ?_)
  let σ := bracketSubstitution A E hS
  have hnat := Functor.tensorMap_comp_substitution (F := A.cobFunctor ℤ)
    (G := fun i => (E i).cobFunctor ℤ) (A.compFunctorIso E ℤ) e
  have hsplit := Functor.tensorMap_comp (A.cobFunctor ℤ)
    (fun i => ((E i).cobFunctor ℤ).tensorMap (e i)) fun i => ((cE i).iso (hS i) (hT i) ℤ).hom
  let a := ((A.comp E).cobFunctor ℤ).tensorMap fun p =>
    e (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2
  have key : ∀ {P : CochainComplex (Mat_ (UndottedCob ℤ 0)) ℤ} (u : _ ⟶ P),
      a ≫ σ.hom ≫ u = ((Functor.tensorComplexSubstitution (F := A.cobFunctor ℤ)
        (G := fun i => (E i).cobFunctor ℤ) (fun i j => (K i j).obj) (A.compFunctorIso E ℤ)).hom ≫
          (A.cobFunctor ℤ).tensorMap fun i => ((E i).cobFunctor ℤ).tensorMap (e i)) ≫ u := fun u =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ u) hnat)
  have hfull : (Functor.tensorComplexSubstitution (F := A.cobFunctor ℤ)
        (G := fun i => (E i).cobFunctor ℤ) (fun i j => (K i j).obj) (A.compFunctorIso E ℤ)).hom ≫
      ((A.cobFunctor ℤ).tensorMap fun i =>
        ((E i).cobFunctor ℤ).tensorMap (e i) ≫ ((cE i).iso (hS i) (hT i) ℤ).hom) ≫
          (cA.iso hT hD ℤ).hom =
      a ≫ σ.hom ≫ ((A.cobFunctor ℤ).tensorMap fun i => ((cE i).iso (hS i) (hT i) ℤ).hom) ≫
        (cA.iso hT hD ℤ).hom := by
    rw [key]
    exact (congrArg (fun t => _ ≫ t ≫ _) hsplit).trans (by simp only [Category.assoc])
  rcases h.iso_eq_or_eq_neg hS hT hD with e' | e'
  · exact .inl ⟨Homotopy.ofEq (hfull.trans (congrArg (a ≫ ·)
      ((congrArg (σ.hom ≫ ·) e').trans (σ.hom_inv_id_assoc _))))⟩
  · exact .inr ⟨Homotopy.ofEq (hfull.trans ((congrArg (a ≫ ·)
      ((congrArg (σ.hom ≫ ·) e').trans ((Preadditive.comp_neg _ _).trans
        (congrArg Neg.neg (σ.hom_inv_id_assoc _))))).trans (Preadditive.comp_neg _ _)))⟩

end Refinement

end BarNatan.Cut

namespace BarNatan.Cut.IsReindexing

variable {d₁ : ℕ} {π : Fin d₁ ≃ Fin d} {A₁ : ArcCode (fun i => k (π i)) 0}
  {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram 0}
  {h : ArcCode.Reindexing π A₁ A} {c₁ : Cut A₁ (fun i => T (π i)) D} {c : Cut A T D}
  {hT : ∀ i, (T i).IsPlanar}

/-- With the holes in another order it is the map of the reindexed cut. -/
theorem formalHom_eq (hc : IsReindexing h c₁ c) (hD : D.IsPlanar) (K : ∀ i, Kob ℤ (k i))
    (e : ∀ i, (K i).obj ⟶ (T i).bracket ℤ (hT i)) :
    (toKobUpToSign ℤ).map (Functor.tensorComplexPermutation (C := fun j => UndottedCob ℤ (k j)) π
        (A₁.cobFunctor ℤ) (A.cobFunctor ℤ) (fun j => (K j).obj) (h.functorIso ℤ)).hom ≫
      c₁.formalHom (K := fun i => K (π i)) hD (fun i => e (π i)) = c.formalHom hD e := by
  have := fun i => (K i).property
  have := fun i => (kobBracket (R := ℤ) (T i) (hT i)).property
  refine ((toKobUpToSign ℤ).map_comp _ _).symm.trans (toKobUpToSign_map_eq ?_)
  have hnat := Functor.tensorMap_comp_permutation (C := fun j => UndottedCob ℤ (k j))
    (H := A₁.cobFunctor ℤ) (F := A.cobFunctor ℤ) π (h.functorIso ℤ) e
  have hmove := (Category.assoc _ _ (c₁.iso (fun i => hT (π i)) hD ℤ).hom).symm.trans
    ((congrArg (· ≫ (c₁.iso (fun i => hT (π i)) hD ℤ).hom) hnat.symm).trans (Category.assoc _ _ _))
  rcases hc.iso_eq_or_eq_neg hT hD with e' | e'
  · exact .inl ⟨Homotopy.ofEq (hmove.trans (congrArg (_ ≫ ·) e'))⟩
  · exact .inr ⟨Homotopy.ofEq
      ((hmove.trans (congrArg (_ ≫ ·) e')).trans (Preadditive.comp_neg _ _))⟩

end BarNatan.Cut.IsReindexing

end Canon

end
