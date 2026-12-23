/-
Chains of maps of algebras with fixed ends are determined by their values.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Faithful
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.DiscreteCells

/-!
# Chains of maps of algebras are determined by their values

Let `Y` be the `Γ`-object of algebras with `n` compatible multiplications in the rows of a
bicategory.  A chain of modifications between maps of algebras has values at all pointed finite sets
under `⟨1⟩`.  The value at the identity of `⟨1⟩` determines the others, because coCartesian 1-cells
lead to them, composition with which is faithful on 2-cells.

## Main results

* `PrTensor.AlgebraPoints.IsCellInclusion.eq_of_pointDiagram_eq`: a cell is determined by its
  diagram.
-/

universe u v w w'

open CategoryTheory Simplicial MonoidalCategory Opposite Bicategory
open InfinityCat HigherCat Published2.DuskinNerve
open CartesianMonoidalCategory (fst snd)
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram exists_map_eq_const
  eq_of_levelValue_eq

namespace PrTensor.AlgebraPoints

variable {B : Type v} [Bicategory.{w, w'} B]
  {P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w w'})}
  (hP : ∀ (x : B) {m : FinPtd.{max v w w'}} (φ : (P.obj x).as ⟶ m), ∃ (y : B) (e : x ⟶ y),
    ComposableArrows.mk₁ (baseMap P e) = ComposableArrows.mk₁ φ ∧ IsUniversalCell (baseMap P) e)
  {n : ℕ} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows B) n} (hι : IsAlgRowsEmbedding (rowsProj P) ι)
  {K : Fin (n + 1 + 1) → SimplexCategory} {L : SSet.{max v w w'}}

include hP hι

/-- A family of chains of algebras has a constant chain on every edge of pointed finite sets, and
composition with it is faithful. -/
theorem exists_map_eq_const {k : SegalGamma} (z : L ⟶ (Y.obj k).obj (op K)) {S : SSet.{max v w w'}}
    {φ : S ⟶ levelDomain n 1 k K ⊗ L} {D : Diagram S (Chains B (chainLength K))}
    (hD : Diagram.homEquiv D = φ ≫ levelHom (z ≫ (ι.app k).app (op K))) {s s' : S _⦋0⦌}
    (E : SSet.Edge s s') {u u' : (gammaUnder.{max v w w'}.obj (op k)) _⦋0⦌} (e : SSet.Edge u u')
    (o : (NDelta.over.{max v w w'} (algebraIndex K)) _⦋0⦌)
    (a : (SSet.stdSimplex.{max v w w'}.obj (mapLength K)) _⦋0⦌) (t : L _⦋0⦌)
    (hE : φ.app _ E.edge =
      (((e.edge, (SSet.Edge.id o).edge), (SSet.Edge.id a).edge), (SSet.Edge.id t).edge)) :
    ∃ α, D.map E = (Functor.const _).obj α ∧
      ∀ {y : B} (p q : _ ⟶ y), Function.Injective fun η : p ⟶ q => α ◁ η := by
  obtain ⟨f, hf, hf'⟩ := exists_atVertices_comp_levelHom hι z o a t
  have h : cellEdge (D.map E) =
      ((rows B).map (toZero ((dropFunctor (n + 1) 1).obj K)).op).app _ (f.app _ e.edge) := by
    refine (toHom_app_edge D E).symm.trans ?_
    refine (congrArg (fun φ => φ.app _ E.edge) hD).trans ?_
    have hσ {X : SSet.{max v w w'}} (x : X _⦋0⦌) : (SSet.Edge.id x).edge =
        (SSet.const x : gammaUnder.obj (op k) ⟶ X).app _ e.edge :=
      congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => X.map φ.op x) (Subsingleton.elim _ _)
    refine Eq.trans ?_ (congrArg (fun φ => φ.app _ e.edge) hf')
    exact congrArg ((levelHom (z ≫ (ι.app k).app (op K))).app _)
      (hE.trans (Prod.ext (Prod.ext (Prod.ext rfl (hσ o)) (hσ a)) (hσ t)))
  obtain ⟨α, hα, hα'⟩ := exists_const_of_cellEdge_eq (B := B)
    (l := op ((dropFunctor (n + 1) 1).obj K)) (F := D.map E) h
  refine ⟨α, hα, fun p q => ?_⟩
  exact whiskerLeft_injective_of_row (P := P) hP (l := op (zeroIndex 1))
    (F := (Functor.const _).obj α) (hα'.symm ▸ hf _) 0

/-- The diagrams of two families of chains of maps are equal if they agree at all places, at the
ends of the maps and at the identity of `⟨1⟩`. -/
theorem ext_of_gammaIdentity (z : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) (f : ⦋1⦌ ⟶ mapLength K)
    {D D' : Diagram (((gammaUnder.{max v w w'}.obj (op (1 : ℕ)) ⊗ NDelta.over (algebraIndex K)) ⊗
      Δ[1]) ⊗ L) (Chains B (chainLength K))}
    (hD' : Diagram.homEquiv D' = (_ ◁ SSet.stdSimplex.map f) ▷ L ≫
      levelHom (z ≫ (ι.app (1 : ℕ)).app (op K)))
    (hp : ∀ i, Chains.eval i D = Chains.eval i D')
    (he : ∀ p, D.comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p) ▷ L) =
      D'.comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p) ▷ L))
    (hc : D.comap ((CartesianMonoidalCategory.lift (SSet.const (Bridge.gammaIdentity (1 : ℕ)))
      (𝟙 (NDelta.over (algebraIndex K))) ▷ Δ[1]) ▷ L) =
        D'.comap ((CartesianMonoidalCategory.lift (SSet.const (Bridge.gammaIdentity (1 : ℕ)))
          (𝟙 (NDelta.over (algebraIndex K))) ▷ Δ[1]) ▷ L)) : D = D' := by
  refine Chains.ext_of_injective hp (he 0) (he 1) fun ⟨u, o⟩ t => ?_
  obtain ⟨e⟩ := exists_edge_gammaIdentity u
  obtain ⟨α, hα, hα'⟩ := exists_map_eq_const hP hι z hD' (prodEdge (prodEdge (prodEdge e (.id o))
    (.id (SSet.stdSimplex.obj₀Equiv.symm 0))) (.id t)) e o
      ((SSet.stdSimplex.map f).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) t
        (Prod.ext (Prod.ext rfl (SSet.σ_naturality_apply (SSet.stdSimplex.map f) 0 _)) rfl)
  refine ⟨(Bridge.gammaIdentity _, o), prodEdge e (.id o), α, hα, hα', ?_⟩
  let E := prodEdge (prodEdge (.id o) edge₁) (.id t)
  have hE : (prodEdge (prodEdge (.id (Bridge.gammaIdentity (1 : ℕ), o)) edge₁) (.id t)).edge =
      (E.map ((CartesianMonoidalCategory.lift (SSet.const (Bridge.gammaIdentity (1 : ℕ)))
        (𝟙 (NDelta.over (algebraIndex K))) ▷ Δ[1]) ▷ L)).edge :=
    Prod.ext (Prod.ext (Prod.ext (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (gammaUnder.obj _).map φ.op _)
      (Subsingleton.elim _ _)) rfl) rfl) rfl
  exact (D.map_heq hE).trans ((congr_arg_heq (fun Z => Diagram.map Z E) hc).trans
    (D'.map_heq hE).symm)

/-- Families of chains of maps with the same ends and the same values at all places are equal if
they have the same value at the identity of `⟨1⟩`. -/
theorem eq_of_levelValue_eq (δ : ⦋1⦌ ≅ mapLength K) {z z' : L ⟶ (Y.obj (1 : ℕ)).obj (op K)}
    (h : ∀ {K' : Fin (n + 1 + 1) → SimplexCategory} (w : K' ⟶ K), K' (Fin.last (n + 1)) = ⦋0⦌ →
      z ≫ (Y.obj (1 : ℕ)).map w.op = z' ≫ (Y.obj (1 : ℕ)).map w.op)
    (h' : ∀ {K' : Fin (n + 1 + 1) → SimplexCategory} (w : K' ⟶ K), K' (Fin.last n).castSucc = ⦋0⦌ →
      z ≫ (Y.obj (1 : ℕ)).map w.op = z' ≫ (Y.obj (1 : ℕ)).map w.op)
    (hv : levelValue (z ≫ (ι.app (1 : ℕ)).app (op K)) =
      levelValue (z' ≫ (ι.app (1 : ℕ)).app (op K))) : z = z' := by
  have := (hι (1 : ℕ) K).1
  refine (cancel_mono ((ι.app (1 : ℕ)).app (op K))).1 ?_
  obtain ⟨D, hD⟩ := Diagram.homEquiv.surjective (levelHom (z ≫ (ι.app (1 : ℕ)).app _))
  obtain ⟨D', hD'⟩ := Diagram.homEquiv.surjective (levelHom (z' ≫ (ι.app (1 : ℕ)).app _))
  have hc {K' : Fin (n + 1 + 1) → SimplexCategory} {w : K' ⟶ K}
      (h : z ≫ (Y.obj (1 : ℕ)).map w.op = z' ≫ (Y.obj (1 : ℕ)).map w.op) :
      (z ≫ (ι.app (1 : ℕ)).app (op K)) ≫ ((rowsAmbient (rows B) n).obj (1 : ℕ)).map w.op =
        (z' ≫ (ι.app (1 : ℕ)).app (op K)) ≫ ((rowsAmbient (rows B) n).obj (1 : ℕ)).map w.op := by
    simp only [Category.assoc, ← (ι.app (1 : ℕ)).naturality]
    exact congrArg (· ≫ (ι.app (1 : ℕ)).app (op K')) h
  obtain ⟨hp, he⟩ := eval_eq_and_comap_eq δ hD hD' (fun w hw => hc (h w hw))
    fun w hw => hc (h' w hw)
  obtain ⟨K', w, e, he', hw⟩ := exists_map_of_entry K (Fin.last (n + 1))
    (SimplexCategory.const ⦋0⦌ _ 0)
  have hw' : IsIso ((takeFunctor (n + 1) 1).map w) := (isIso_pi_iff _).2 fun a =>
    hw _ (Fin.castSucc_lt_last a).ne
  refine levelHom_ext (hD.symm.trans ((congrArg Diagram.homEquiv ?_).trans hD'))
    (levelBase_eq_of_place (hc (h w (SimplexCategory.skeletal ⟨e⟩).symm)) hw')
  let A : SSet.{max v w w'} := NDelta.over (algebraIndex K)
  let U : SSet.{max v w w'} := gammaUnder.obj (op (1 : ℕ))
  let ψ : (U ⊗ A) ⊗ Δ[1] ⟶ levelDomain n 1 (1 : ℕ) K := (U ⊗ A) ◁ SSet.stdSimplex.map δ.hom
  let i : A ⊗ Δ[1] ⟶ (U ⊗ A) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (SSet.const (Bridge.gammaIdentity (1 : ℕ))) (𝟙 A) ▷ Δ[1]
  have hψ : IsIso ψ := isIso_whiskerLeft_map _ δ.isIso_hom
  have hi : i ▷ L ≫ ψ ▷ L = (A ◁ SSet.stdSimplex.map δ.hom) ▷ L ≫ atIdentity n 1 K ▷ L := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
    exact congrArg (· ▷ L) (MonoidalCategory.whisker_exchange _ _).symm
  have hv' : D.comap (atIdentity n 1 K ▷ L) = D'.comap (atIdentity n 1 K ▷ L) :=
    comap_eq_of_comp_eq ((congrArg (_ ≫ ·) hD).trans ((levelValue_eq _).symm.trans
      (hv.trans ((levelValue_eq _).trans (congrArg (_ ≫ ·) hD'.symm)))))
  refine comap_injective (f := ψ ▷ L) inferInstance (ext_of_gammaIdentity hP hι z' δ.hom
    ((homEquiv_comap _ D').trans (congrArg (_ ≫ ·) hD'))
      (fun i => congrArg (Diagram.comap (ψ ▷ L)) (hp i)) he ?_)
  exact (congrArg (fun φ => D.comap φ) hi).trans
    ((congrArg (Diagram.comap ((A ◁ SSet.stdSimplex.map δ.hom) ▷ L)) hv').trans
      (congrArg (fun φ => D'.comap φ) hi).symm)

/-- A chain of modifications with fixed ends is determined by its diagram. -/
theorem IsCellInclusion.eq_of_pointDiagram_eq {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
    {j : X ⟶ Y.obj (1 : ℕ)} (hj : ∀ K, Mono (j.app K)) {H S : SSet.{max v w w'}}
    {m : H ⟶ X.obj (op K)} (hm : IsCellInclusion X m) (δ : ⦋1⦌ ≅ mapLength K)
    (hK : chainLength K ≠ ⦋0⦌) (e : S ≅ chainDomain n 1 K) {z z' : H _⦋0⦌}
    (h : pointDiagram (j ≫ ι.app (1 : ℕ)) e.hom (m.app _ z) =
      pointDiagram (j ≫ ι.app (1 : ℕ)) e.hom (m.app _ z')) : z = z' := by
  let i := m ≫ j.app _
  have hi : Mono i := @mono_comp _ _ _ _ _ _ hm.mono _ (hj _)
  have he (a : Fin (n + 1 + 1)) (ha : K a ≠ ⦋0⦌) {K' : Fin (n + 1 + 1) → SimplexCategory}
      (w : K' ⟶ K) (hw : K' a = ⦋0⦌) : ((SSet.const z : Δ[0] ⟶ _) ≫ i) ≫ (Y.obj (1 : ℕ)).map w.op =
        ((SSet.const z' : Δ[0] ⟶ _) ≫ i) ≫ (Y.obj (1 : ℕ)).map w.op := by
    obtain ⟨v, hv⟩ := (hm.hasConstantEnds a ha).map j w hw
    have h' (z : H _⦋0⦌) : ((SSet.const z : Δ[0] ⟶ _) ≫ i) ≫ (Y.obj (1 : ℕ)).map w.op =
        SSet.const v := (Category.assoc _ _ _).trans (congrArg (SSet.const z ≫ ·) hv)
    exact (h' z).trans (h' z').symm
  have hv : pointValue (((j ≫ ι.app (1 : ℕ)).app _).app _ (m.app _ z)) =
      pointValue (((j ≫ ι.app (1 : ℕ)).app _).app _ (m.app _ z')) :=
    (cancel_epi e.hom).1 (Diagram.homEquiv.symm.injective h)
  have hc (z : H _⦋0⦌) : ((SSet.const z : Δ[0] ⟶ _) ≫ i) ≫ (ι.app (1 : ℕ)).app _ =
      SSet.const (((j ≫ ι.app (1 : ℕ)).app _).app _ (m.app _ z)) :=
    (congrArg (· ≫ _) (SSet.const_comp z i)).trans (SSet.const_comp _ _)
  have hc' (z : H _⦋0⦌) : levelValue (((SSet.const z : Δ[0] ⟶ _) ≫ i) ≫ (ι.app (1 : ℕ)).app _) =
      fst _ _ ≫ pointValue (((j ≫ ι.app (1 : ℕ)).app _).app _ (m.app _ z)) :=
    (congrArg levelValue (hc z)).trans (levelValue_const _)
  have hz : (SSet.const z : Δ[0] ⟶ _) = SSet.const z' := (cancel_mono i).1
    (eq_of_levelValue_eq hP hι δ (he _ hK) (he _ (mapLength_ne_zero δ))
      ((hc' z).trans ((congrArg (_ ≫ ·) hv).trans (hc' z').symm)))
  have hz' := congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hz
  exact (SSet.const_app_vertex _ _).symm.trans (hz'.trans (SSet.const_app_vertex _ _))

end PrTensor.AlgebraPoints
