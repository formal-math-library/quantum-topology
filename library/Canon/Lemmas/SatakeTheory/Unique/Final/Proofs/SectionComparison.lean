import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.Families
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.DiscreteSections
import Canon.Lemmas.SatakeTheory.Unique.Linear.LinearMaps

/-!
# Maps of families compared by their values on a section

Two maps `Φ` and `Ψ` out of a family with an adjunction to a family with doubling are naturally
equivalent over the base as soon as their composites with the right adjoint have isomorphic values
on the unit section, naturally in the base and compatibly with the unit of the adjunction, if these
values span discrete spaces of maps and both maps are limits of their cobar constructions.

## Main results

* `SatakeTheory.FamilyAdjunction.areNaturallyEquivalentOver_of_section`: the comparison for an
  isomorphism of functors out of the homotopy category of the base.
* `SatakeTheory.FamilyAdjunction.areNaturallyEquivalentOver_of_functors`: the same with the composites
  of functors written out.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat LanglandsStatement
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)

noncomputable section

namespace SatakeTheory

/-- A transformation between functors written in two ways has the same values. -/
theorem heq_app_eqToHom {C D : Type*} [Category C] [Category D] {F G F' G' : C ⥤ D} (hF : F' = F)
    (hG : G = G') (α : F ⟶ G) (X : C) : (eqToHom hF ≫ α ≫ eqToHom hG).app X ≍ α.app X := by
  subst hF hG
  simp

/-- The transformation of a homotopy over the base has values over identities. -/
theorem isHomLift_homotopyHo {K A : SSet.{w}} [Quasicategory A]
    {p : K ⟶ nerve FactorisationOperad.{w}} {q : A ⟶ nerve FactorisationOperad.{w}} {Φ Ψ : K ⟶ A}
    {h : K ⊗ Δ[1] ⟶ A} (h₀ : ι₀ ≫ h = Φ) (h₁ : ι₁ ≫ h = Ψ) (hq : h ≫ q = fst _ _ ≫ p)
    (y : ((truncation 2).obj K).HomotopyCategory) :
    (indexFunctor q).IsHomLift (𝟙 ((indexFunctor p).obj y)) ((homotopyHo h h₀ h₁).app y) := by
  refine isHomLift_homMk q (component h h₀ h₁ y.as.as) _ ?_
  refine (congrArg (q.app _) (component_eq_app_σ h y.as.as)).trans
    ((congrArg (fun f : K ⊗ Δ[1] ⟶ _ => f.app _ (K.σ 0 y.as.as, SSet.yonedaEquiv (𝟙 Δ[1])))
      hq).trans ((SSet.σ_naturality_apply p 0 y.as.as).trans ?_))
  exact (congrArg ((nerve FactorisationOperad.{w}).σ 0) (nerveEquiv.symm_apply_apply _).symm).trans
    (nerve.σ₀_mk₀_eq ((indexFunctor p).obj y))

/-- Squares of equal edges. -/
theorem IsSquare.congr {Z : SSet.{w}} {a b c d a' b' c' d' : Z _⦋1⦌} (h : IsSquare a b c d)
    (ha : a' = a) (hb : b' = b) (hc : c' = c) (hd : d' = d) : IsSquare a' b' c' d' := by
  subst ha hb hc hd
  exact h

namespace BesideBase

open MapsExtending

variable {T A : SSet.{w}} {p : T ⟶ nerve FactorisationOperad.{w}}
  {o : nerve FactorisationOperad.{w} ⟶ T} (ho : o ≫ p = 𝟙 _) {q : A ⟶ nerve FactorisationOperad.{w}}
  {j : (baseOperators.preimage p : SSet.{w}) ⟶ A}

/-- The values of a restriction to a section. -/
theorem atSection_comp_valueAt (X : (nerve FactorisationOperad.{w}) _⦋0⦌) :
    atSection ho (q := q) (j := j) ≫ valueAt _ _ q _ X = valueAt _ p q j (o.app _ X) := by
  rw [comp_valueAt, atSection, whiskerLeft_lift, lift_whiskerRight_assoc, const_comp, valueAt]

/-- The restriction of a map to a section. -/
theorem atSection_vertex {Ξ : T ⟶ A} (hΞ : Ξ ≫ q = p)
    (hΞj : (baseOperators.preimage p).ι ≫ Ξ = j) :
    (atSection ho).app _ (vertex Ξ hΞ hΞj) = vertex (o ≫ Ξ) (by rw [Category.assoc, hΞ, ho])
      (by
        rw [← hΞj]
        rfl) := by
  refine SSet.yonedaEquiv.symm.injective (MapsExtending.hom_ext ?_)
  rw [← yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
    whiskerLeft_const, MonoidalCategory.whiskerLeft_comp, Category.assoc, atSection,
    whiskerLeft_lift, whisker_exchange_assoc, whiskerLeft_const, whiskerRight_fst_assoc]

end BesideBase

namespace FamilyAdjunction

open MapsExtending BesideBase

variable {R T A : SSet.{w}} {p : R ⟶ nerve FactorisationOperad.{w}}
  {p' : T ⟶ nerve FactorisationOperad.{w}} {q : A ⟶ nerve FactorisationOperad.{w}}
  {o : nerve FactorisationOperad.{w} ⟶ T} {i : (baseOperators.preimage p' : SSet.{w}) ⟶ R}
  {j : (baseOperators.preimage p' : SSet.{w}) ⟶ A} [Quasicategory R]
  (adj : FamilyAdjunction i (baseOperators.preimage p').ι p p')

/-- The unit on homotopy categories. -/
@[reducible] def unitHo : mapHo (𝟙 R) ⟶ mapHo (adj.left ≫ adj.right) :=
  homotopyHo adj.unit adj.ι₀_unit adj.ι₁_unit

omit [Quasicategory R] in
/-- The value of the composite with the monad at an object. -/
theorem valueAt_direct_inverse (y : T _⦋0⦌)
    (e : MapsExtending (baseOperators.preimage p').ι p' q j _⦋1⦌) :
    (valueAt _ p' q j y).app _ ((adj.direct q j).app _ ((adj.inverse q j).app _ e)) =
      (valueAt _ p' q j (adj.left.app _ (adj.right.app _ y))).app _ e := by
  have h := (congrArg (adj.inverse q j ≫ ·) (precompMap_comp_valueAt (q := q) (j := j) adj.right
    adj.right_comp adj.comp_right y)).trans (precompMap_comp_valueAt _ _ _ _)
  exact congrArg (fun f : MapsExtending (baseOperators.preimage p').ι p' q j ⟶ A => f.app _ e) h

omit [Quasicategory R] in
/-- The value of the coaction is that of the unit. -/
theorem valueAt_coaction {Φ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j) (y : T _⦋0⦌) :
    (valueAt _ p' q j y).app _ (adj.coaction hΦ hΦj) =
      ((component adj.unit adj.ι₀_unit adj.ι₁_unit (adj.right.app _ y)).map Φ).edge := by
  refine (valueAt_edge y).trans ?_
  rw [lift_whiskerRight_assoc, const_comp]
  exact SSet.yonedaEquiv_comp _ _

variable (ho : o ≫ p' = 𝟙 _) (hT : HasDoubling p' o) (hq : IsCoCartesianFibration q)
  (hA : ∀ Y : FactorisationOperad.{w}, SplitsFibre q (positionMap Y)) [Quasicategory A]
  {Φ Ψ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j) (hΨ : Ψ ≫ q = p) (hΨj : i ≫ Ψ = j)
  (hΦl : IsCobarLimit q adj.unit adj.ι₀_unit Φ) (hΨl : IsCobarLimit q adj.unit adj.ι₀_unit Ψ)
  {C : Set (T ⟶ A)} (hCΦ : adj.right ≫ Φ ∈ C) (hCΨ : adj.right ≫ Ψ ∈ C)
  (hC : ∀ Ξ ∈ C, adj.right ≫ adj.left ≫ Ξ ∈ C)
  (hlin : ∀ Ξ ∈ C, ∀ e, IsCoCartesianEdge p' e → p'.app _ e ∈ linearArrows →
    IsCoCartesianEdge q (Ξ.app _ e))
  {Q : Set (A _⦋0⦌)} (hCQ : ∀ Ξ ∈ C, ∀ X, (o ≫ Ξ).app _ X ∈ Q)
  (hfill : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{w}) ⟶ A.mapSpace x y),
    ∃ σ : Δ[n + 2] ⟶ A.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)

include ho hT hq hA hΦ hΦj hΨ hΨj hΦl hΨl hCΦ hCΨ hC hlin hCQ hfill

/-- **Maps of families whose values on a section are isomorphic** are naturally equivalent, if the
isomorphism is natural and compatible with the unit of the adjunction. -/
theorem areNaturallyEquivalentOver_of_section
    (β : nerveHoFunctor (o ≫ adj.right ≫ Φ) ≅ nerveHoFunctor (o ≫ adj.right ≫ Ψ))
    (hβ : ∀ X, (indexFunctor q).IsHomLift (𝟙 X) (β.hom.app X))
    (hβ₀ : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) →
      ∃ h, β.hom.app X = eqToHom h)
    (hsq : ∀ ε : mapHo (adj.right ≫ Φ) ⟶ mapHo (adj.right ≫ Ψ),
      (∀ y, (indexFunctor q).IsHomLift (𝟙 ((indexFunctor p').obj y)) (ε.app y)) →
        (∀ X, ε.app ((nerveHoFunctor o).obj X) = β.hom.app X) → ∀ X,
          ε.app ((nerveHoFunctor o).obj X) ≫ (mapHo Ψ).map (adj.unitHo.app
            ((mapHo adj.right).obj ((nerveHoFunctor o).obj X))) =
              (mapHo Φ).map (adj.unitHo.app ((mapHo adj.right).obj ((nerveHoFunctor o).obj X))) ≫
                ε.app ((mapHo adj.left).obj ((mapHo adj.right).obj ((nerveHoFunctor o).obj X)))) :
    AreNaturallyEquivalentOver q Φ Ψ := by
  have := hq.1
  obtain ⟨g, hg, hg'⟩ := exists_trivialFibration_atSection (j := j) ho hT hq hA
  let G : Set (MapsExtending (baseOperators.preimage p').ι p' q j _⦋0⦌) :=
    {y | ∃ Ξ ∈ C, ∃ hΞ hΞj, y = vertex Ξ hΞ hΞj}
  have hGl : ∀ y ∈ G, y ∈ linearMaps p' q j := by
    rintro _ ⟨Ξ, hΞC, hΞ, hΞj, rfl⟩
    exact (vertex_mem_linearMaps_iff hΞ hΞj).2 (hlin Ξ hΞC)
  have hGfill : ∀ y ∈ G, ∀ z ∈ G, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{w}) ⟶
      (MapsExtending (baseOperators.preimage p').ι p' q j).mapSpace y z),
      ∃ σ : Δ[n + 2] ⟶ (MapsExtending (baseOperators.preimage p').ι p' q j).mapSpace y z,
        ∂Δ[n + 2].ι ≫ σ = β := by
    rintro _ ⟨Ξ, hΞC, hΞ, hΞj, rfl⟩ _ ⟨Ξ', hΞC', hΞ', hΞj', rfl⟩ n β
    refine exists_filler_mapSpace_of_full hg hg' (hGl _ ⟨_, hΞC, hΞ, hΞj, rfl⟩)
      (hGl _ ⟨_, hΞC', hΞ', hΞj', rfl⟩) ?_ β
    rw [atSection_vertex, atSection_vertex]
    exact MapsExtending.exists_filler_mapSpace Q hfill (hCQ _ hΞC) (hCQ _ hΞC') n
  have hs : ∀ {Φ : R ⟶ A}, i ≫ Φ = j →
      baseOperators.ι ≫ o ≫ adj.right ≫ Φ = baseSection ho ≫ j := fun {Φ} h =>
    (congrArg (fun f => baseSection ho ≫ f ≫ Φ) adj.comp_right).trans
      (congrArg (baseSection ho ≫ ·) h)
  have hr : ∀ {Φ : R ⟶ A}, Φ ≫ q = p → (adj.right ≫ Φ) ≫ q = p' := fun {Φ} h => by
    rw [Category.assoc, h, adj.right_comp]
  have hrj : ∀ {Φ : R ⟶ A}, i ≫ Φ = j → (baseOperators.preimage p').ι ≫ adj.right ≫ Φ = j :=
    fun {Φ} h => (congrArg (· ≫ Φ) adj.comp_right).trans h
  have hvalue : ∀ (X : FactorisationOperad.{w}) (e : MapsExtending _ p' q j _⦋1⦌),
      (valueAt _ _ q _ (nerveEquiv.symm X)).app _ ((atSection ho).app _ e) =
        (valueAt _ p' q j (o.app _ (nerveEquiv.symm X))).app _ e := fun X e =>
    congrArg (fun f : MapsExtending _ p' q j ⟶ A => f.app _ e)
      (atSection_comp_valueAt ho (nerveEquiv.symm X))
  obtain ⟨e₀, he₀, hv⟩ := exists_edge_of_natIso (t := baseOperators.ι)
    (j := baseSection ho ≫ j) hfill (hΦ := by
      rw [Category.assoc, hr hΦ, ho]) (hΦj := hs hΦj) (hΨ := by
      rw [Category.assoc, hr hΨ, ho]) (hΨj := hs hΨj)
      (hCQ _ hCΦ) (hCQ _ hCΨ) β hβ fun X ⟨Y, hY⟩ => hβ₀ X (by
        have h := (vertex_mem_fullSubcomplex_iff _).1 Y.2
        rw [show Y.1 = _ from hY] at h
        exact h)
  have hGΦ : vertex (adj.right ≫ Φ) (hr hΦ) (hrj hΦj) ∈ G := ⟨_, hCΦ, hr hΦ, hrj hΦj, rfl⟩
  have hGΨ : vertex (adj.right ≫ Ψ) (hr hΨ) (hrj hΨj) ∈ G := ⟨_, hCΨ, hr hΨ, hrj hΨj, rfl⟩
  obtain ⟨e, he⟩ := exists_edge_of_full hg hg' (hGl _ hGΦ) (hGl _ hGΨ)
    (e₀.ofEq (atSection_vertex ho (hr hΦ) (hrj hΦj)).symm
      (atSection_vertex ho (hr hΨ) (hrj hΨj)).symm)
  obtain ⟨h, hhq, hhj, h₀, h₁, heh⟩ := exists_eq_edge e
  have hec : ∀ y, (valueAt _ p' q j y).app _ e.edge = (component h h₀ h₁ y).edge := fun y => by
    rw [heh]
    exact valueAt_edge y
  let ε : mapHo (adj.right ≫ Φ) ⟶ mapHo (adj.right ≫ Ψ) := homotopyHo h h₀ h₁
  have hε : ∀ y, (indexFunctor q).IsHomLift (𝟙 ((indexFunctor p').obj y)) (ε.app y) :=
    isHomLift_homotopyHo h₀ h₁ hhq
  have hεβ : ∀ X, ε.app ((nerveHoFunctor o).obj X) = β.hom.app X := fun X => by
    rw [← hv X]
    refine congrArg HomotopyCategory.homMk (congrArg Edge.toTruncated (Edge.ext ?_))
    exact (hec _).symm.trans ((hvalue X _).symm.trans (congrArg _ he))
  have hd : ∀ {Φ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j),
      (adj.direct q j).app _ (vertex Φ hΦ hΦj) = vertex (adj.right ≫ Φ) (hr hΦ) (hrj hΦj) :=
    fun hΦ hΦj => precompMap_vertex _ _ _ hΦ hΦj
  have hl : ∀ {Ξ : T ⟶ A} (hΞ : Ξ ≫ q = p') (hΞj : (baseOperators.preimage p').ι ≫ Ξ = j),
      (adj.direct q j).app _ ((adj.inverse q j).app _ (vertex Ξ hΞ hΞj)) =
        vertex (adj.right ≫ adj.left ≫ Ξ)
          (hr (by rw [Category.assoc, hΞ, adj.left_comp]))
          (hrj ((congrArg (· ≫ Ξ) adj.comp_left).trans hΞj)) := fun hΞ hΞj =>
    (congrArg _ (precompMap_vertex _ _ _ hΞ hΞj)).trans (hd _ _)
  have hlG : ∀ y ∈ G, (adj.direct q j).app _ ((adj.inverse q j).app _ y) ∈ G := by
    rintro _ ⟨Ξ, hΞC, hΞ, hΞj, rfl⟩
    exact ⟨_, hC Ξ hΞC, _, _, hl hΞ hΞj⟩
  refine FamilyAdjunction.areNaturallyEquivalentOver hq adj hΦ hΦj hΨ hΨj hΦl hΨl G hlG
    (by rwa [hd]) (by rwa [hd]) hGfill e.edge (by rw [hd, e.src_eq]) (by rw [hd, e.tgt_eq])
    (isInvertibleEdge_of_full hg hg' (Set.mem_of_eq_of_mem e.src_eq (hGl _ hGΦ))
      (Set.mem_of_eq_of_mem e.tgt_eq (hGl _ hGΨ)) ?_) ?_
  · rw [he]
    exact he₀
  have hGQ : ∀ y ∈ G, ∀ v, (valueAt _ _ q _ v).app _ ((atSection ho).app _ y) ∈ Q := by
    rintro _ ⟨Ξ, hΞC, hΞ, hΞj, rfl⟩ v
    rw [atSection_vertex, valueAt_vertex]
    exact hCQ Ξ hΞC v
  have hc : ∀ {Φ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j),
      ∃ c : Edge (vertex (adj.right ≫ Φ) (hr hΦ) (hrj hΦj)) ((adj.direct q j).app _
        ((adj.inverse q j).app _ (vertex (adj.right ≫ Φ) (hr hΦ) (hrj hΦj)))),
          c.edge = adj.coaction hΦ hΦj := fun {Φ} hΦ hΦj => by
    refine ⟨Edge.mk (adj.coaction hΦ hΦj) (edge_src ?_) ((edge_tgt ?_).trans (hl _ _).symm), rfl⟩
    · rw [ι₀_comp_assoc, reassoc_of% adj.ι₀_unit]
    · rw [ι₁_comp_assoc, reassoc_of% adj.ι₁_unit]
  obtain ⟨cΦ, hcΦ⟩ := hc hΦ hΦj
  obtain ⟨cΨ, hcΨ⟩ := hc hΨ hΨj
  rw [← hcΦ, ← hcΨ]
  refine isSquare_of_full hg hg' (hGl _ hGΦ) (hGl _ hGΨ) (hGl _ (hlG _ hGΦ)) (hGl _ (hlG _ hGΨ)) e
    cΨ cΦ ((e.map (adj.inverse q j)).map (adj.direct q j)) ?_
  refine isSquare_of_valueAt hfill (hGQ _ hGΦ) (hGQ _ hGΨ) (hGQ _ (hlG _ hGΦ)) (hGQ _ (hlG _ hGΨ))
    (e.map (atSection ho)) (cΨ.map (atSection ho)) (cΦ.map (atSection ho))
      (((e.map (adj.inverse q j)).map (adj.direct q j)).map (atSection ho)) fun v => ?_
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective v
  have hlv : (valueAt _ p' q j (o.app _ (nerveEquiv.symm X))).app _ ((adj.direct q j).app _
      ((adj.inverse q j).app _ e.edge)) =
        (component h h₀ h₁ (adj.left.app _ (adj.right.app _ (o.app _ (nerveEquiv.symm X))))).edge :=
    (adj.valueAt_direct_inverse _ _).trans (hec _)
  refine IsSquare.congr ((isSquare_iff (component h h₀ h₁ (o.app _ (nerveEquiv.symm X)))
    ((component adj.unit adj.ι₀_unit adj.ι₁_unit
      (adj.right.app _ (o.app _ (nerveEquiv.symm X)))).map Ψ)
    ((component adj.unit adj.ι₀_unit adj.ι₁_unit
      (adj.right.app _ (o.app _ (nerveEquiv.symm X)))).map Φ)
    (component h h₀ h₁ (adj.left.app _ (adj.right.app _ (o.app _ (nerveEquiv.symm X)))))).2
      (hsq ε hε hεβ X)) ((hvalue X _).trans (hec _))
        ((hvalue X _).trans ((congrArg _ hcΨ).trans (adj.valueAt_coaction hΨ hΨj _)))
          ((hvalue X _).trans ((congrArg _ hcΦ).trans (adj.valueAt_coaction hΦ hΦj _)))
            ((hvalue X _).trans hlv)

/-- **Maps of families whose values on a section are isomorphic** are naturally equivalent, for an
isomorphism between composites of functors of homotopy categories. -/
theorem areNaturallyEquivalentOver_of_functors
    (β : nerveHoFunctor (o ≫ adj.right) ⋙ mapHo Φ ≅ nerveHoFunctor (o ≫ adj.right) ⋙ mapHo Ψ)
    (hβ : ∀ X, (indexFunctor q).IsHomLift (𝟙 X) (β.hom.app X))
    (hβ₀ : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) →
      ∃ h, β.hom.app X = eqToHom h)
    (hsq : ∀ (η : 𝟭 _ ⟶ mapHo adj.left ⋙ mapHo adj.right)
      (ε : mapHo adj.right ⋙ mapHo Φ ⟶ mapHo adj.right ⋙ mapHo Ψ),
      (∀ x, (indexFunctor p).IsHomLift (𝟙 ((indexFunctor p).obj x)) (η.app x)) →
      (∀ y, (indexFunctor q).IsHomLift (𝟙 ((indexFunctor p').obj y)) (ε.app y)) →
        (∀ X, ε.app ((nerveHoFunctor o).obj X) = β.hom.app X) → ∀ X,
          ε.app ((nerveHoFunctor o).obj X) ≫
              (mapHo Ψ).map (η.app ((mapHo adj.right).obj ((nerveHoFunctor o).obj X))) =
            (mapHo Φ).map (η.app ((mapHo adj.right).obj ((nerveHoFunctor o).obj X))) ≫
              ε.app ((mapHo adj.left).obj ((mapHo adj.right).obj ((nerveHoFunctor o).obj X)))) :
    AreNaturallyEquivalentOver q Φ Ψ := by
  have hid : 𝟭 _ = mapHo (𝟙 R) := HomotopyCategory.functor_ext (fun _ => rfl) fun x y e =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  let η : 𝟭 _ ⟶ mapHo adj.left ⋙ mapHo adj.right := eqToHom hid ≫ adj.unitHo ≫
    eqToHom (mapHo_comp _ _)
  have hη : ∀ x, η.app x = adj.unitHo.app x := fun x => eq_of_heq (heq_app_eqToHom _ _ _ x)
  let β' : nerveHoFunctor (o ≫ adj.right ≫ Φ) ≅ nerveHoFunctor (o ≫ adj.right ≫ Ψ) :=
    eqToIso (nerveHoFunctor_comp (o ≫ adj.right) Φ).symm ≪≫ β ≪≫
      eqToIso (nerveHoFunctor_comp (o ≫ adj.right) Ψ)
  have hβ' : ∀ X, β'.hom.app X = β.hom.app X := fun X => eq_of_heq
    (heq_app_eqToHom (nerveHoFunctor_comp _ Φ).symm (nerveHoFunctor_comp _ Ψ) β.hom X)
  refine adj.areNaturallyEquivalentOver_of_section ho hT hq hA hΦ hΦj hΨ hΨj hΦl hΨl hCΦ hCΨ hC
    hlin hCQ hfill β' (fun X => hβ' X ▸ hβ X) (fun X hX => hβ' X ▸ hβ₀ X hX) fun ε hε hεβ X => ?_
  let ε' : mapHo adj.right ⋙ mapHo Φ ⟶ mapHo adj.right ⋙ mapHo Ψ :=
    eqToHom (mapHo_comp _ _).symm ≫ ε ≫ eqToHom (mapHo_comp _ _)
  have hε' : ∀ y, ε'.app y = ε.app y := fun y => eq_of_heq (heq_app_eqToHom _ _ _ y)
  have h := hsq η ε' (fun x => hη x ▸ isHomLift_homotopyHo _ _ adj.unit_comp x)
    (fun y => hε' y ▸ hε y) (fun X => (hε' _).trans ((hεβ X).trans (hβ' X))) X
  rwa [hε', hε', hη] at h

end FamilyAdjunction

end SatakeTheory

end
