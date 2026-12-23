import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.CartesianChains
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.CartesianCylinder
import Canon.Lemmas.SatakeTheory.Tori.Scalars.OutputReading

/-!
# Backward lifts of spaces of chains

The spaces over operations and animated algebras are the nerves of categories of chains over the
operations and the reduced algebras.  So paths lift backwards along maps of operations along which
chains have cartesian lifts.

## Main results

* `SatakeTheory.liftsBackwardsAlong_of_isPullback`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {E : Type (u + 1)} [Category.{u} E] {p : E ⥤ Operation π × CommAlgCat.{u} k}

/-- The edge of a cylinder with constant second component. -/
theorem homotopyEdge_whiskerLeft {A B C D K : SSet.{u}} (P : C ⊗ Δ[1] ⟶ K) (α : C ⟶ A) (r : A ⟶ B)
    (q : K ⊗ B ⟶ D) (c : C _⦋0⦌) :
    (homotopyEdge (lift P (fst _ _ ≫ α) ≫ K ◁ r ≫ q) c).edge =
      q.app _ (P.app _ (C.σ 0 c, yonedaEquiv (𝟙 Δ[1])), (α ≫ r).app (op ⦋1⦌) (C.σ 0 c)) :=
  rfl

/-- The arrows of a cylinder of chains of operations over constant algebras. -/
theorem homEquiv_reducedChainsOver {C : SSet.{u + 1}} (θ : C ⟶ nerve (Arrow (Operation π)))
    (α : C ⟶ animatedAlgebras k) (c : C _⦋0⦌) :
    Arrow.mk (nerve.homEquiv (homotopyEdge
        (lift (nerveArrowCylinder θ) (fst _ _ ≫ α) ≫ reducedChainsOver k) c)) =
      Arrow.mk (((nerveEquiv (θ.app (op ⦋0⦌) c)).hom,
          𝟙 (nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))) :
          ((((nerveEquiv (θ.app (op ⦋0⦌) c)).left,
            nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))) :
              Operation π × CommAlgCat.{u} k) ⟶ ((nerveEquiv (θ.app (op ⦋0⦌) c)).right, _)) := by
  refine congrArg (fun z : ComposableArrows (Operation π × CommAlgCat.{u} k) 1 => Arrow.mk z.hom)
    (((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans ?_ :
      ComposableArrows.mk₁ _ = ComposableArrows.mk₁ _)
  have h₁ := arrowCylinder_component θ c
  have h₂ : (α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋1⦌) (C.σ 0 c) =
      ComposableArrows.mk₁
        (𝟙 (nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))) := by
    rw [σ_naturality_apply, show (α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c =
      ComposableArrows.mk₀ (nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) c))
      from ComposableArrows.ext₀ rfl, nerve.σ₀_mk₀_eq]
    rfl
  refine (homotopyEdge_whiskerLeft _ _ _ _ _).trans
    ((congrArg₂ (fun a b => (chainsOver k).app (op ⦋1⦌) (a, b)) h₁ h₂).trans ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The operation and the algebra of a chain of operations with algebras. -/
theorem nerveEquiv_reducedChainsOver {C : SSet.{u + 1}} (K : C ⟶ nerve (Operation π))
    (α : C ⟶ animatedAlgebras k) (v : C _⦋0⦌) :
    nerveEquiv ((lift K α ≫ reducedChainsOver k).app (op ⦋0⦌) v) = ((nerveEquiv (K.app (op ⦋0⦌) v),
      nerveEquiv ((α ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) v)) :
        Operation π × CommAlgCat.{u} k) :=
  rfl

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve E}

/-- **Spaces of chains lift backwards** along maps of operations along which chains over reduced
algebras have cartesian lifts. -/
theorem liftsBackwardsAlong_of_isPullback
    (hc : IsPullback (lift ω a) c (reducedChainsOver k) (nerveMap p))
    {P : Arrow (Operation π) → Prop}
    (hP : ∀ (f : Arrow (Operation π)) (R : CommAlgCat.{u} k), P f → IsReduced R → ∀ y : E,
      p.obj y = (f.right, R) → ∃ (x : E) (m : x ⟶ y), p.IsStronglyCartesian
        ((f.hom, 𝟙 R) : ((f.left, R) : Operation π × CommAlgCat.{u} k) ⟶ (f.right, R)) m) :
    LiftsBackwardsAlong ω a P := by
  intro C θ hθ A w hw hA
  obtain ⟨h, hh⟩ : ∃ h : C ⊗ Δ[1] ⟶ nerve (Operation π) ⊗ animatedAlgebras k,
      h = lift (nerveArrowCylinder θ) (fst _ _ ≫ w ≫ a) := ⟨_, rfl⟩
  have h₁ : ι₁ ≫ h = w ≫ lift ω a := by
    rw [hh, comp_lift, comp_lift, ι₁_nerveArrowCylinder, hw, ι₁_fst_assoc]
  have hAh : A.ι ▷ Δ[1] ≫ h = fst _ _ ≫ A.ι ≫ w ≫ lift ω a := by
    simp only [hh, comp_lift, hA, whiskerRight_fst_assoc]
  obtain ⟨G, hG₁, hG, hGA⟩ := exists_cartesian_cylinder p (w ≫ c) (h ≫ reducedChainsOver k)
    (by rw [reassoc_of% h₁, hc.w, Category.assoc]) A
    (by rw [reassoc_of% hAh, hc.w, Category.assoc]) fun v => by
      let R : CommAlgCat.{u} k :=
        nerveEquiv (((w ≫ a) ≫ animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) v)
      have hy : p.obj (nerveEquiv ((w ≫ c).app (op ⦋0⦌) v)) =
          ((nerveEquiv (θ.app (op ⦋0⦌) v)).right, R) := by
        have e : (w ≫ c) ≫ nerveMap p =
            lift (θ ≫ nerveMap Arrow.rightFunc) (w ≫ a) ≫ reducedChainsOver k := by
          rw [Category.assoc, ← hc.w, ← Category.assoc, comp_lift, hw]
        change nerveEquiv (((w ≫ c) ≫ nerveMap p).app (op ⦋0⦌) v) = _
        rw [e]
        exact nerveEquiv_reducedChainsOver _ _ v
      obtain ⟨x, m, hm⟩ := hP (nerveEquiv (θ.app (op ⦋0⦌) v)) R (hθ v)
        ((Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)) _ hy
      refine ⟨x, m, isStronglyCartesian_of_mk_eq _ ?_ hm⟩
      rw [hh]
      exact (homEquiv_reducedChainsOver θ (w ≫ a) v).symm
  refine ⟨hc.lift h G hG.symm, hc.hom_ext ?_ ?_, hc.hom_ext ?_ ?_, ?_, ?_⟩
  · rw [Category.assoc, hc.lift_fst, h₁]
  · rw [Category.assoc, hc.lift_snd, hG₁]
  · rw [Category.assoc, hc.lift_fst, hAh]
    simp only [Category.assoc]
  · rw [Category.assoc, hc.lift_snd, hGA]
    simp only [Category.assoc]
  · simpa [hh] using hc.lift_fst h G hG.symm =≫ fst _ _
  · simpa [hh] using hc.lift_fst h G hG.symm =≫ snd _ _

end SatakeTheory

end
