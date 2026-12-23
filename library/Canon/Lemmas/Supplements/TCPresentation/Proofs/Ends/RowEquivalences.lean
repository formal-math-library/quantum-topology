/-
Equivalences of algebras lift along restriction to two ends, in every row.
-/
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Ends.EquivalenceLifts
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Ends.MonomorphismEdges

/-!
# Lifting equivalences of algebras in the rows

The algebras of a row have the objects of those of the row at `(0, …, 0)`, and their equivalences up
to homotopy if the degeneracies between the rows are homotopy monomorphisms.  So equivalences of
algebras lift along restriction to two disjoint ends in every row.

## Main results

* `Supplements.liftsEquivalences_lift_of_diag`: lifting along homotopy monomorphisms.
* `Supplements.liftsEquivalences_rowAlgRestrict`: the rows.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open Checks.MoritaMapping (LiftsEquivalences)

noncomputable section

namespace Supplements

section Ends

variable {P P₀ Q Q₀ : SSet.{u}} [Quasicategory P₀] [Quasicategory Q] [Quasicategory Q₀]
  {p₀ p₁ : P ⟶ P₀} {q₀ q₁ : Q ⟶ Q₀} {s : P ⟶ Q} {t : P₀ ⟶ Q₀}

omit [Quasicategory Q] in
/-- An equivalence between images under a homotopy monomorphism of cores is homotopic to the image
of an equivalence. -/
theorem exists_equivalence_of_diag
    (ht : IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap t) (SSet.coreMap t)) {a b : P₀ _⦋0⦌}
    {e : Edge (t.app _ a) (t.app _ b)} (he : IsEquivalenceEdge_o e) :
    ∃ f : Edge a b, IsEquivalenceEdge_o f ∧
      Nonempty (Edge.CompStruct (f.map t) (Edge.id _) e) := by
  have := SSet.kanComplex_core_of_quasicategory P₀
  have := SSet.kanComplex_core_of_quasicategory Q₀
  let E : Edge ((SSet.coreMap t).app _ ⟨a, Canon.vertex_mem_core a⟩)
      ((SSet.coreMap t).app _ ⟨b, Canon.vertex_mem_core b⟩) :=
    Edge.mk ⟨e.edge, SSet.edge_mem_core (isEquivalenceEdge_of_edge_eq (e := e) rfl he)⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  obtain ⟨f, ⟨c⟩⟩ := exists_edge_of_diag ht E
  exact ⟨f.map (SSet.core P₀).ι, isEquivalenceEdge_of_edge_eq (P₀.map_id_apply _ _)
    (f.edge.2 (𝟙 _)), ⟨c.map (SSet.core Q₀).ι⟩⟩

/-- Equivalences lift along the ends `q₀`, `q₁` if they lift along the ends `p₀`, `p₁` of a
simplicial set with the same objects and the ends differ by a homotopy monomorphism of cores. -/
theorem liftsEquivalences_lift_of_diag [InnerFibration (lift q₀ q₁)]
    (hp : LiftsEquivalences (lift p₀ p₁)) (w₀ : p₀ ≫ t = s ≫ q₀) (w₁ : p₁ ≫ t = s ≫ q₁)
    (ht : IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap t) (SSet.coreMap t))
    (hs : Function.Surjective (s.app (op ⦋0⦌))) (ht₀ : Function.Surjective (t.app (op ⦋0⦌))) :
    LiftsEquivalences (lift q₀ q₁) := by
  intro x e hx he
  obtain ⟨x, rfl⟩ := hs x
  have hw : ∀ {p : P ⟶ P₀} {q : Q ⟶ Q₀} (_ : p ≫ t = s ≫ q) {n : SimplexCategoryᵒᵖ}
      (y : P.obj n), q.app _ (s.app _ y) = t.app _ (p.app _ y) := fun {_ _} w {n} y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app w.symm n) y
  have key : ∀ {p : P ⟶ P₀} {q : Q ⟶ Q₀} (_ : p ≫ t = s ≫ q) (r : Q₀ ⊗ Q₀ ⟶ Q₀)
      (_ : lift q₀ q₁ ≫ r = q), ∃ (b : P₀ _⦋0⦌) (f : Edge (p.app _ x) b) (T : Q₀ _⦋2⦌),
        IsEquivalenceEdge_o f ∧ Q₀.δ 2 T = t.app _ f.edge ∧ Q₀.δ 0 T = Q₀.σ 0 (t.app _ b) ∧
          Q₀.δ 1 T = r.app _ e := by
    intro p q w r hr
    obtain ⟨b, hb⟩ := ht₀ (Q₀.δ 0 (r.app _ e))
    let E : Edge (t.app _ (p.app _ x)) (t.app _ b) := Edge.mk (r.app _ e) (by
      rw [← hw w, ← hr, ← δ_naturality_apply, hx]
      rfl) hb.symm
    have hE := isEquivalenceEdge_of_edge_eq (e := Edge.mk' (r.app _ e)) (e' := E) rfl
      (isEquivalenceEdge_mk'_app he r)
    obtain ⟨f, hf, ⟨c⟩⟩ := exists_equivalence_of_diag ht hE
    exact ⟨b, f, c.simplex, hf, c.d₂, c.d₀, c.d₁⟩
  obtain ⟨b₀, f₀, T₀, hf₀, h₀₂, h₀₀, h₀₁⟩ :=
    key w₀ (fst _ _) (CartesianMonoidalCategory.lift_fst _ _)
  obtain ⟨b₁, f₁, T₁, hf₁, h₁₂, h₁₀, h₁₁⟩ :=
    key w₁ (snd _ _) (CartesianMonoidalCategory.lift_snd _ _)
  obtain ⟨y, hyx, hyf, hy⟩ := hp x (f₀.edge, f₁.edge) (Prod.ext f₀.src_eq f₁.src_eq)
    (isEquivalenceEdge_prod (isEquivalenceEdge_of_edge_eq (e := f₀) rfl hf₀)
      (isEquivalenceEdge_of_edge_eq (e := f₁) rfl hf₁))
  have hy₀ : q₀.app _ (s.app _ y) = t.app _ f₀.edge :=
    (hw w₀ y).trans (congrArg (t.app _) (congrArg Prod.fst hyf))
  have hy₁ : q₁.app _ (s.app _ y) = t.app _ f₁.edge :=
    (hw w₁ y).trans (congrArg (t.app _) (congrArg Prod.snd hyf))
  have hend : ∀ {q : Q ⟶ Q₀} {a b : P₀ _⦋0⦌} (f : Edge a b)
      (_ : q.app _ (s.app _ y) = t.app _ f.edge),
      Q₀.σ 0 (t.app _ b) = q.app _ (Q.σ 0 (Q.δ 0 (s.app _ y))) := fun {q a b} f h => by
    refine (congrArg (Q₀.σ 0) ?_).trans (σ_naturality_apply q 0 _).symm
    refine Eq.trans ?_ (δ_naturality_apply q 0 _).symm
    rw [h, ← δ_naturality_apply, f.tgt_eq]
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_two_simplex_of_innerFibration (p := lift q₀ q₁) inferInstance
    (s.app _ y) (Q.σ 0 (Q.δ 0 (s.app _ y))) (δ_comp_σ_succ_apply 0 _).symm
    ((T₀, T₁) : (Q₀ ⊗ Q₀ : SSet.{u}) _⦋2⦌) (Prod.ext (h₀₂.trans hy₀.symm) (h₁₂.trans hy₁.symm))
    (Prod.ext (h₀₀.trans (hend f₀ hy₀)) (h₁₀.trans (hend f₁ hy₁)))
  refine ⟨Q.δ 1 σ, ?_, ?_, ?_⟩
  · rw [← hyx, δ_naturality_apply, ← hσ₂]
    exact δ_comp_δ_self_apply (i := (1 : Fin 2)) σ
  · rw [δ_naturality_apply, hσ]
    exact Prod.ext h₀₁ h₁₁
  · refine (Canon.isEquivalenceEdge_triangle σ ?_).1 ?_
    · rw [hσ₀]
      exact isEquivalenceEdge_σ _
    · rw [hσ₂]
      exact isEquivalenceEdge_mk'_app hy s

end Ends

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} (k : SegalGamma)
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)
  (hmono : ∀ (l : Fin m → SimplexCategory) (c : NFin.{u} _⦋0⦌) (j : ℕ),
    IsHomotopyPullback (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c))))
  (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)

include hmono in
/-- The algebras of the row at `(0, …, 0)` form a homotopy monomorphism into those of a row. -/
theorem isHomotopyPullback_diag_coreMap_rowAlgShift :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap (rowAlgShift k I hπ hdeg (toZero l)))
      (SSet.coreMap (rowAlgShift k I hπ hdeg (toZero l))) := by
  have := fun l => quasicategory_valueHom hπ (k := k) (I := I) (l := l)
  have := fun l => quasicategory_rowAlg (n := n) hπ k I l
  have := fun (Q : SSet.{u}) [Quasicategory Q] => SSet.kanComplex_core_of_quasicategory Q
  refine isHomotopyPullback_diag_of_comp (s := SSet.coreMap (rowAlgValue π k I l))
    (isHomotopyPullback_diag_coreMap_of_point
      (isHomotopyPullback_diag_coreMap_rowAlgValue hπ (Δ[0] : SSet.{u}))) ?_
  rw [← SSet.coreMap_comp, rowAlgShift_value, SSet.coreMap_comp]
  exact isHomotopyPullback_diag_comp
    (isHomotopyPullback_diag_coreMap_of_point
      (isHomotopyPullback_diag_coreMap_rowAlgValue hπ (Δ[0] : SSet.{u})))
    (isHomotopyPullback_diag_coreMap_of_point
      (isHomotopyPullback_diag_coreMap_valueMap k I hπ hdeg hmono l (Δ[0] : SSet.{u})))

include hmono in
/-- Equivalences of algebras of a row lift along restriction of a short shape to two disjoint
ends. -/
theorem liftsEquivalences_rowAlgRestrict {I J : Fin 1 → SimplexCategory} (hJ : ∀ i, (J i).len ≤ 1)
    {f g : I ⟶ J} (hf : ∀ i, Mono (f i)) (hg : ∀ i, Mono (g i)) {i : Fin 1}
    (hfg : ∀ x y, f i x ≠ g i y) :
    LiftsEquivalences (lift (rowAlgRestrict (1 : ℕ) hπ hdeg le_rfl hgood l f)
      (rowAlgRestrict (1 : ℕ) hπ hdeg le_rfl hgood l g)) := by
  have := fun I l => quasicategory_rowAlg (n := 1) hπ (1 : ℕ) I l
  have := innerFibration_lift_rowAlgRestrict (1 : ℕ) hπ hdeg le_rfl hgood l hf hg hfg
  exact liftsEquivalences_lift_of_diag
    (liftsEquivalences_rowAlgRestrict_zero hπ hdeg hgood hJ hf hg hfg)
    (rowAlgRestrict_shift _ hπ hdeg le_rfl hgood _ f _)
    (rowAlgRestrict_shift _ hπ hdeg le_rfl hgood _ g _)
    (isHomotopyPullback_diag_coreMap_rowAlgShift _ hπ hdeg hmono _ l)
    (exists_eq_rowAlgShift_toZero _ _ hπ hdeg) (exists_eq_rowAlgShift_toZero _ _ hπ hdeg)

end Supplements
