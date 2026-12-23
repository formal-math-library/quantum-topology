import Canon.Bridge.Proofs.Export.Higher.MatchingWeighted
import Canon.Lemmas.HigherCat.NerveIsofibration

/-!
# Simplicial spaces whose levels are nerves of groupoids

The horns of dimension at least two in the nerve of a groupoid have exactly one filler. So a
simplicial space whose levels are such nerves is discretely fibrant as soon as the two ends of
edges in its levels lift against monomorphisms of simplicial sets.

## Main results

* `BraidedDualizability.BrTensModel.isDiscretelyFibrant_of_uniqueFillers`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel

open Export.MatchingWeighted

variable {S : Canon.SimplicialSpace.{u}}

/-- The simplices of a fixed dimension in the levels of a simplicial space. -/
abbrev simplicesOfLevels (S : Canon.SimplicialSpace.{u}) (n : SimplexCategory) : SSet.{u} :=
  S ⋙ (evaluation _ _).obj (op n)

/-- The operators between the simplices in the levels of a simplicial space. -/
abbrev simplicesOfLevelsMap (S : Canon.SimplicialSpace.{u}) {m n : SimplexCategory} (f : m ⟶ n) :
    simplicesOfLevels S n ⟶ simplicesOfLevels S m :=
  Functor.whiskerLeft S ((evaluation _ _).map f.op)

/-- A natural family of maps is a map into the mapping space out of a discrete simplicial space. -/
theorem exists_map_of_family {K T : SSet.{u}} (y : ∀ j, K.obj j → (T ⟶ S.obj j))
    (hy : ∀ ⦃i j⦄ (f : i ⟶ j) (x : K.obj i), y i x ≫ S.map f = y j (K.map f x)) :
    ∃ φ : T ⟶ Canon.mapSpace (Canon.discreteSpace K) S, ∀ j x, φ ≫ evalAt S x = y j x := by
  let ψ : Canon.discreteSpace K ⋙ tensorRight T ⟶ S :=
    { app := fun j ↦
        { app := fun l ↦ ↾fun p ↦ (y j p.1).app l p.2
          naturality := fun l l' a ↦ by
            ext ⟨x, t⟩
            exact NatTrans.naturality_apply (y j x) a t }
      naturality := fun i j f ↦ by
        apply SSet.hom_ext
        intro l
        ext ⟨x, t⟩
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hy f x) l) t).symm }
  refine ⟨Canon.mapSpace.homEquiv.symm ψ, fun j x ↦ ?_⟩
  apply SSet.hom_ext
  intro l
  ext t
  exact congrArg ((y j x).app l) ((SSet.yonedaEquiv (n := l.unop)).apply_symm_apply t)

/-- A simplicial space is discretely fibrant if the horns of dimension at least two in its levels
have exactly one filler and the ends of the edges in its levels lift against monomorphisms. -/
theorem isDiscretelyFibrant_of_uniqueFillers
    (h₁ : ∀ b (n : ℕ) (i : Fin (n + 3)) (f : (Λ[n + 2, i] : SSet.{u}) ⟶ S.obj b),
      ∃! y : Δ[n + 2] ⟶ S.obj b, Λ[n + 2, i].ι ≫ y = f)
    (h₂ : ∀ i : Fin 2, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (simplicesOfLevelsMap S (SimplexCategory.δ (n := 0) i))) : S.IsDiscretelyFibrant := by
  intro K L c hc
  have hcx : ∀ {j} (k : K.obj j), Canon.mapSpace.precomp (Canon.discreteSpaceMap c) S ≫
      evalAt S k = evalAt S (c.app j k) := fun k ↦ rfl
  rw [fibration_iff]
  intro A B _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hsq : ∀ {j} (k : K.obj j), t ≫ evalAt S (c.app j k) = Λ[n + 1, i].ι ≫ b ≫ evalAt S k :=
    fun k ↦ by rw [← hcx, ← Category.assoc, sq.w, Category.assoc]
  cases n with
  | zero =>
    obtain ⟨j, hj, hj'⟩ : ∃ j : Fin 2, ∃ _ : j ≠ i, ∀ j' ≠ i, j' = j := by
      fin_cases i
      exacts [⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩]
    have hv : SSet.horn.ι.{u} i j hj ≫ Λ[0 + 1, i].ι = SSet.stdSimplex.δ j := SSet.horn.ι_ι i j hj
    generalize hv₀ : SSet.horn.ι.{u} i j hj = v at hv
    let F : L ⟶ simplicesOfLevels S ⦋0⦌ :=
      { app := fun p ↦ ↾fun x ↦ SSet.yonedaEquiv (X := S.obj p) (n := ⦋0⦌) (v ≫ t ≫ evalAt S x)
        naturality := fun p q f ↦ by
          ext x
          refine (congrArg (fun y ↦ SSet.yonedaEquiv (v ≫ t ≫ y)) (evalAt_map S f x).symm).trans ?_
          exact SSet.yonedaEquiv_comp (v ≫ t ≫ evalAt S x) (S.map f) }
    let B : K ⟶ simplicesOfLevels S ⦋1⦌ :=
      { app := fun p ↦ ↾fun x ↦ SSet.yonedaEquiv (X := S.obj p) (n := ⦋1⦌) (b ≫ evalAt S x)
        naturality := fun p q f ↦ by
          ext x
          refine (congrArg (fun y ↦ SSet.yonedaEquiv (b ≫ y)) (evalAt_map S f x).symm).trans ?_
          exact SSet.yonedaEquiv_comp (b ≫ evalAt S x) (S.map f) }
    have hF : CommSq B c (simplicesOfLevelsMap S (SimplexCategory.δ (n := 0) j)) F := ⟨by
      ext p k
      refine (SSet.stdSimplex.yonedaEquiv_δ_comp (b ≫ evalAt S k) j).symm.trans
        (congrArg SSet.yonedaEquiv ?_)
      exact (congrArg (· ≫ b ≫ evalAt S k) hv).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) (hsq k).symm))⟩
    have := h₂ j c hc
    have hz : ∀ p x, SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm (hF.lift.app p x) =
        v ≫ t ≫ evalAt S x := fun p x ↦ by
      refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ j).trans ?_
      rw [Equiv.symm_apply_eq]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hF.fac_right p) x
    obtain ⟨φ, hφ⟩ := exists_map_of_family (T := Δ[1])
      (fun p x ↦ SSet.yonedaEquiv.symm (hF.lift.app p x)) fun p q f x ↦ by
        refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
        exact (NatTrans.naturality_apply hF.lift f x).symm
    refine CommSq.HasLift.mk' ⟨φ, hom_ext fun p x ↦ ?_, hom_ext fun p x ↦ ?_⟩
    · refine SSet.horn.hom_ext' fun j' h' ↦ ?_
      obtain rfl := hj' j' h'
      rw [hv₀, ← hz, ← hφ, Category.assoc, ← hv, Category.assoc]
    · rw [Category.assoc, hcx, hφ, Equiv.symm_apply_eq]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hF.fac_left p) x
  | succ n =>
    choose y hy hy' using fun (j : SimplexCategoryᵒᵖ) (x : L.obj j) ↦ h₁ j n i (t ≫ evalAt S x)
    obtain ⟨φ, hφ⟩ := exists_map_of_family y fun i j f x ↦ hy' _ _ _
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.map f) (hy i x)).trans
        ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) (evalAt_map S f x)))))
    refine CommSq.HasLift.mk' ⟨φ, hom_ext fun j x ↦ ?_, hom_ext fun j x ↦ ?_⟩
    · rw [Category.assoc, hφ, hy]
    · rw [Category.assoc, hcx, hφ]
      exact (hy' _ _ _ (hsq x).symm).symm

end BraidedDualizability.BrTensModel
