import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Unions of components of simplicial sets

A subcomplex is a union of components when a simplex with one vertex in it lies in it.  A weak
homotopy equivalence restricts to a weak homotopy equivalence between a union of components of the
target and its preimage.

## Main definitions

* `StableMappingClass.PositiveBoundary.IsComponentUnion A`.

## Main results

* `StableMappingClass.PositiveBoundary.IsComponentUnion.isWeakEquivalence_lift`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (fst)

universe u

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {X Y W : SSet.{u}}

/-- A subcomplex is a union of components: a simplex with a vertex in it lies in it. -/
def IsComponentUnion (A : X.Subcomplex) : Prop :=
  ∀ (L : SimplexCategoryᵒᵖ) (v : L ⟶ op ⦋0⦌) (σ : X.obj L),
    X.map v σ ∈ A.obj _ → σ ∈ A.obj L

namespace IsComponentUnion

variable {A : X.Subcomplex}

/-- The preimage of a union of components is one. -/
theorem preimage {B : Y.Subcomplex} (hB : IsComponentUnion B) (f : X ⟶ Y) :
    IsComponentUnion (B.preimage f) := fun L v σ h =>
  hB L v (f.app L σ) (by rw [← NatTrans.naturality_apply]; exact h)

/-- A simplex lies in a union of components exactly when one of its faces does. -/
theorem map_mem_iff (hA : IsComponentUnion A) {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (σ : X.obj L) : X.map φ σ ∈ A.obj L' ↔ σ ∈ A.obj L := by
  refine ⟨fun h => ?_, fun h => A.map φ h⟩
  let v : L' ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ L'.unop 0).op
  exact hA L (φ ≫ v) σ (by rw [Functor.map_comp]; exact A.map v h)

/-- Vertices in one component lie in a union of components together. -/
theorem mem_iff_of_π₀_eq (hA : IsComponentUnion A) {x y : X _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : x ∈ A.obj _ ↔ y ∈ A.obj _ := by
  replace h := (SSet.π₀.mk_eq_mk_iff x y).1 h
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    have h₀ : X.δ 1 e.edge ∈ A.obj _ ↔ e.edge ∈ A.obj _ := hA.map_mem_iff _ _
    have h₁ : X.δ 0 e.edge ∈ A.obj _ ↔ e.edge ∈ A.obj _ := hA.map_mem_iff _ _
    rw [e.src_eq] at h₀
    rw [e.tgt_eq] at h₁
    exact h₀.trans h₁.symm
  | refl a => exact Iff.rfl
  | symm a b _ e => exact e.symm
  | trans a b c _ _ e e' => exact e.trans e'

open Classical in
/-- A map on a union of components, extended by a constant. -/
def extend (hA : IsComponentUnion A) (w : W _⦋0⦌) (g : (A : SSet) ⟶ W) : X ⟶ W where
  app L := ↾fun σ => if h : σ ∈ A.obj L then g.app L ⟨σ, h⟩ else (SSet.const w : X ⟶ W).app L σ
  naturality L L' φ := by
    ext σ
    change dite _ _ _ = W.map φ (dite _ _ _)
    by_cases h : σ ∈ A.obj L
    · exact ((dif_pos ((hA.map_mem_iff φ σ).2 h)).trans
        (NatTrans.naturality_apply g φ ⟨σ, h⟩)).trans (congrArg (W.map φ) (dif_pos h).symm)
    · exact ((dif_neg fun h' => h ((hA.map_mem_iff φ σ).1 h')).trans
        (NatTrans.naturality_apply (SSet.const w : X ⟶ W) φ σ)).trans
          (congrArg (W.map φ) (dif_neg h).symm)

variable (hA : IsComponentUnion A) (w : W _⦋0⦌) (g : (A : SSet) ⟶ W) {L : SimplexCategoryᵒᵖ}
  {σ : X.obj L}

/-- On the union of components the extension is the map. -/
theorem extend_app_of_mem (h : σ ∈ A.obj L) : (hA.extend w g).app L σ = g.app L ⟨σ, h⟩ :=
  dif_pos h

/-- Off the union of components the extension is constant. -/
theorem extend_app_of_notMem (h : σ ∉ A.obj L) :
    (hA.extend w g).app L σ = (SSet.const w : X ⟶ W).app L σ :=
  dif_neg h

/-- The extension restricts to the map. -/
theorem ι_extend : A.ι ≫ hA.extend w g = g := by
  ext L σ
  exact dif_pos σ.2

/-- The simplices of a cylinder over a union of components, as a cylinder. -/
def cylinderPart : (A.preimage (fst X (Δ[1] : SSet.{u})) : SSet) ⟶ (A : SSet) ⊗ Δ[1] where
  app _ := ↾fun z => (⟨z.1.1, z.2⟩, z.1.2)
  naturality _ _ _ := rfl

/-- Extensions of homotopic maps are homotopic. -/
def extendHomotopy {g g' : (A : SSet) ⟶ W} (H : SSet.Homotopy g g') :
    SSet.Homotopy (hA.extend w g) (hA.extend w g') :=
  homotopyOfEnds ((hA.preimage (fst X Δ[1])).extend w (cylinderPart ≫ H.h))
    (by
      ext L σ
      by_cases h : σ ∈ A.obj L
      · exact (((hA.preimage (fst X Δ[1])).extend_app_of_mem w _ (σ := (SSet.ι₀.app L σ)) h).trans
          (congrArg (fun k : (A : SSet) ⟶ W => k.app L ⟨σ, h⟩) H.h₀)).trans
            (hA.extend_app_of_mem w _ h).symm
      · exact ((hA.preimage (fst X Δ[1])).extend_app_of_notMem w _ (σ := (SSet.ι₀.app L σ)) h).trans
          (hA.extend_app_of_notMem w _ h).symm)
    (by
      ext L σ
      by_cases h : σ ∈ A.obj L
      · exact (((hA.preimage (fst X Δ[1])).extend_app_of_mem w _ (σ := (SSet.ι₁.app L σ)) h).trans
          (congrArg (fun k : (A : SSet) ⟶ W => k.app L ⟨σ, h⟩) H.h₁)).trans
            (hA.extend_app_of_mem w _ h).symm
      · exact ((hA.preimage (fst X Δ[1])).extend_app_of_notMem w _ (σ := (SSet.ι₁.app L σ)) h).trans
          (hA.extend_app_of_notMem w _ h).symm)

/-- Extension on homotopy classes. -/
def extendClass :
    HomotopyClass (A : SSet) W → HomotopyClass X W :=
  Quot.lift (fun g => HomotopyClass.mk (hA.extend w g))
    fun _ _ ⟨H⟩ => HomotopyClass.mk_eq_of_homotopy (hA.extendHomotopy w H)

/-- **Weak equivalences restrict to unions of components.** -/
theorem isWeakEquivalence_lift {B : Y.Subcomplex} (hB : IsComponentUnion B) {f : X ⟶ Y}
    (hf : IsWeakEquivalence f) (fB : (A : SSet) ⟶ (B : SSet)) (hfB : fB ≫ B.ι = A.ι ≫ f)
    (hA : ∀ L (σ : X.obj L), σ ∈ A.obj L ↔ f.app L σ ∈ B.obj L) : IsWeakEquivalence fB := by
  have hA' : IsComponentUnion A := fun L v σ h => (hA L σ).2
    (hB L v _ (by rw [← NatTrans.naturality_apply]; exact (hA _ _).1 h))
  intro W _
  -- extension commutes with the map
  have key : ∀ (w : W _⦋0⦌) (h : (B : SSet) ⟶ W),
      f ≫ hB.extend w h = hA'.extend w (fB ≫ h) := by
    intro w h
    ext L σ
    by_cases hσ : σ ∈ A.obj L
    · exact ((hB.extend_app_of_mem w h ((hA L σ).1 hσ)).trans (congrArg (h.app L) (Subtype.ext
        (congrArg (fun k : (A : SSet) ⟶ Y => k.app L ⟨σ, hσ⟩) hfB).symm))).trans
          (hA'.extend_app_of_mem w (fB ≫ h) hσ).symm
    · exact (hB.extend_app_of_notMem w h fun h' => hσ ((hA L σ).2 h')).trans
        (hA'.extend_app_of_notMem w (fB ≫ h) hσ).symm
  -- a map on the part of the target needs a vertex there only when there is one in the source
  have hvert : ∀ (g : (A : SSet) ⟶ W) {L} (σ : (B : SSet).obj L), Nonempty (W _⦋0⦌) := by
    intro g L σ
    let b : Y _⦋0⦌ := Y.map (SimplexCategory.const ⦋0⦌ L.unop 0).op σ.1
    obtain ⟨c, hc⟩ := (bijective_mapπ₀_of_bijective_precomp fun S => hf (discrete.obj S)).2
      (SSet.π₀.mk b)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨g.app _ ⟨x, (hA _ x).2 ((hB.mem_iff_of_π₀_eq hc).2
      (B.map (SimplexCategory.const ⦋0⦌ L.unop 0).op σ.2))⟩⟩
  have hempty : IsEmpty (W _⦋0⦌) → ∀ (g : (A : SSet) ⟶ W) {L} (σ : (B : SSet).obj L), False :=
    fun hW g L σ => hW.false (hvert g σ).some
  constructor
  · intro c c' hc
    obtain ⟨h, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨h', rfl⟩ := HomotopyClass.mk_surjective c'
    rcases isEmpty_or_nonempty (W _⦋0⦌) with hW | ⟨⟨w⟩⟩
    · refine congrArg HomotopyClass.mk (NatTrans.ext (funext fun L => ?_))
      ext σ
      exact (hempty hW (fB ≫ h) σ).elim
    · have e := congrArg (hA'.extendClass w) hc
      simp only [HomotopyClass.precomp_mk] at e
      have e' : HomotopyClass.mk (hB.extend w h) = HomotopyClass.mk (hB.extend w h') := by
        refine (hf W).1 ?_
        simp only [HomotopyClass.precomp_mk, key]
        exact e
      simpa only [ι_extend] using HomotopyClass.mk_comp_congr_right B.ι e'
  · intro c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    rcases isEmpty_or_nonempty (W _⦋0⦌) with hW | ⟨⟨w⟩⟩
    · let h : (B : SSet) ⟶ W :=
        { app := fun L => ↾fun σ => (hempty hW g σ).elim
          naturality := fun L L' φ => by ext σ; exact (hempty hW g σ).elim }
      refine ⟨HomotopyClass.mk h, congrArg HomotopyClass.mk (NatTrans.ext (funext fun L => ?_))⟩
      ext σ
      exact (hempty hW g (fB.app L σ)).elim
    · obtain ⟨k, hk⟩ := (hf W).2 (HomotopyClass.mk (hA'.extend w g))
      obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective k
      refine ⟨HomotopyClass.mk (B.ι ≫ k), ?_⟩
      have e := HomotopyClass.mk_comp_congr_right A.ι
        (show HomotopyClass.mk (f ≫ k) = HomotopyClass.mk (hA'.extend w g) from hk)
      rw [ι_extend] at e
      rw [HomotopyClass.precomp_mk, ← Category.assoc, hfB, Category.assoc]
      exact e

end IsComponentUnion

end StableMappingClass.PositiveBoundary
