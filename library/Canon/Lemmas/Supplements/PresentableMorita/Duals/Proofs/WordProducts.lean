/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CartesianProduct.Proofs.Segal
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.InfinityCat.PrLExchange.AdjointableAlong
import Canon.Lemmas.InfinityCat.PrLExchange.ComponentSquares
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.TensorColimits

/-!
# The objects over a word are a product

The objects of a family of presentable infinity-categories are the families of objects of its
members.  So a square between families of the same length preserves cartesian arrows if in each
entry two opposite sides are equivalences.

## Main definitions and results

* `Supplements.PrLModel.familyObjectsProj`: the objects of families.
* `Supplements.PrLModel.isEquivalence_pi_lift`: they are products.
* `InfinityCat.IsInvertibleEntry`: an arrow between families is invertible in one entry.
* `Supplements.PrLModel.preservesCartesianAlong`
* `InfinityCat.catElements.exists_isEquivalence_fibreQCat`: the members of restricted families.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- Projections of a product followed by equivalences are jointly an equivalence. -/
theorem isEquivalence_pi_lift_of_piSSetProj {K : Type} {X Y : K → SSet.{u}} {E : ∀ j, X j ⟶ Y j}
    (hE : ∀ j, IsEquivalence (E j)) {F : ∀ j, piSSet X ⟶ Y j}
    (hF : ∀ j, AreNaturallyEquivalent (F j) (piSSetProj j ≫ E j)) : IsEquivalence (Pi.lift F) := by
  have hX j : Quasicategory (X j) := (hE j).1
  have hY j : Quasicategory (Y j) := (hE j).2.1
  have : IsIso (Pi.lift fun j => piSSetProj (X := X) j) :=
    isIso_pi_lift_of_bijective _ _ (fun d x y h => funext h) fun d z => ⟨z, fun j => rfl⟩
  have : Quasicategory (piSSet X) :=
    quasicategory_of_iso (asIso (Pi.lift fun j => piSSetProj (X := X) j)).symm
  have e : (Pi.lift fun j => piSSetProj (X := X) j) ≫ Limits.Pi.map E =
      Pi.lift fun j => piSSetProj j ≫ E j := Pi.hom_ext _ _ fun j => by simp
  refine (e ▸ (isEquivalence_of_isIso _).comp (isEquivalence_piMap E hE)).of_areNaturallyEquivalent
    (.pi_lift fun j => (hF j).symm)

/-- Functors that correspond under equivalences to those of a product make a product. -/
theorem isEquivalence_pi_lift_of_squares {K : Type} {A A' : SSet.{u}} {B B' : K → SSet.{u}}
    {i : A ⟶ A'} (hi : IsEquivalence i) {b : ∀ j, B j ⟶ B' j} (hb : ∀ j, IsEquivalence (b j))
    {F : ∀ j, A ⟶ B j} (hF : IsEquivalence (Pi.lift F)) {F' : ∀ j, A' ⟶ B' j}
    (h : ∀ j, AreNaturallyEquivalent (i ≫ F' j) (F j ≫ b j)) : IsEquivalence (Pi.lift F') := by
  have hB' j : Quasicategory (B' j) := (hb j).2.1
  have e₁ : i ≫ Pi.lift F' = Pi.lift fun j => i ≫ F' j := Pi.hom_ext _ _ fun j => by simp
  have e₂ : Pi.lift F ≫ Limits.Pi.map b = Pi.lift fun j => F j ≫ b j :=
    Pi.hom_ext _ _ fun j => by simp
  refine hi.of_comp_left ((hF.comp (isEquivalence_piMap b hb)).of_areNaturallyEquivalent ?_)
  rw [e₁, e₂]
  exact .pi_lift fun j => (h j).symm

/-- **The infinity-category of a family is the product** of those of its members. -/
theorem PrLTensor.isEquivalence_pi_lift {n : ℕ} {x : PrLTensor.{w, u} _⦋0⦌}
    (hx : PrLTensor.proj.app _ x = NFin.pt n) {y : Fin n → PrLTensor.{w, u} _⦋0⦌}
    {e : ∀ j, Edge x (y j)} (he : ∀ j, PrLTensor.proj.app _ (e j).edge = (NFin.rho n j).edge ∧
      IsCoCartesianEdge PrLTensor.proj (e j).edge) :
    IsEquivalence (Pi.lift fun j => (CatInfty.functor ((e j).map toCatInfty)).hom) := by
  obtain ⟨⟨k, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain rfl : k = n := congrArg (fun v : NFin.{u + 1} _⦋0⦌ => (nerveEquiv v).card) hx
  choose E hE hF using fun j => exists_isEquivalence_of_rho (e j) (he j).2 j (he j).1 j rfl
  exact isEquivalence_pi_lift_of_piSSetProj hE hF

variable {V : SSet.{u}}

/-- An arrow between families of length `n` is *invertible at `k`* if its composites with the
projections to the entry `k` of the target are projections. -/
def IsInvertibleEntry (q : V ⟶ NFin.{u}) {n : ℕ} (k : Fin n) (d : V _⦋1⦌) : Prop :=
  ∀ t : V _⦋2⦌, V.δ 2 t = d → q.app _ (V.δ 0 t) = (NFin.rho n k).edge →
    IsCoCartesianEdge q (V.δ 0 t) → IsCoCartesianEdge q (V.δ 1 t)

variable {q : V ⟶ NFin.{u}} {n : ℕ} {k : Fin n}

/-- It is enough to check this for one projection. -/
theorem isInvertibleEntry_of_exists (hq : InnerFibration q) {x x' z : V _⦋0⦌} {d : Edge x x'}
    {r : Edge x' z} {s : Edge x z} (h : Edge.CompStruct d r s)
    (hr : q.app _ r.edge = (NFin.rho n k).edge) (hrc : IsCoCartesianEdge q r.edge)
    (hs : IsCoCartesianEdge q s.edge) : IsInvertibleEntry q k d.edge := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have d₁₀ (t : V _⦋2⦌) : V.δ 1 (V.δ 0 t) = V.δ 0 (V.δ 2 t) :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t).symm
  have d₀₀ (t : V _⦋2⦌) : V.δ 0 (V.δ 0 t) = V.δ 0 (V.δ 1 t) :=
    δ_comp_δ_self_apply (i := (0 : Fin 2)) t
  have d₁₁ (t : V _⦋2⦌) : V.δ 1 (V.δ 1 t) = V.δ 1 (V.δ 2 t) :=
    δ_comp_δ_self_apply (i := (1 : Fin 2)) t
  intro t ht hr' hrc'
  let r' : Edge x' (V.δ 0 (V.δ 0 t)) := Edge.mk (V.δ 0 t) (by rw [d₁₀, ht, d.tgt_eq]) rfl
  let s' : Edge x (V.δ 0 (V.δ 0 t)) :=
    Edge.mk (V.δ 1 t) (by rw [d₁₁, ht, d.src_eq]) (d₀₀ t).symm
  obtain ⟨σ, σ₂, σ₁, -⟩ := hrc.exists_two_simplex r'.edge (r'.src_eq.trans r.src_eq.symm)
    (NFin.{u}.σ 1 (NFin.rho n k).edge) ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hr.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) _).trans hr'.symm)
  let κ : Edge z (V.δ 0 (V.δ 0 t)) := Edge.mk (V.δ 0 σ) (by rw [d₁₀, σ₂, r.tgt_eq])
    (by rw [d₀₀, σ₁]; exact r'.tgt_eq)
  have hκ : IsCoCartesianEdge q κ.edge :=
    IsCoCartesianEdge.second_of_triangle hq σ (σ₂.symm ▸ hrc) (σ₁.symm ▸ hrc')
  have h₁ := (TwoCells.nonempty_compStruct_iff d r s).1 ⟨h⟩
  have h₂ := (TwoCells.nonempty_compStruct_iff r κ r').1 ⟨Edge.CompStruct.mk σ σ₂ rfl σ₁⟩
  have h₃ := (TwoCells.nonempty_compStruct_iff d r' s').1 ⟨Edge.CompStruct.mk t ht rfl rfl⟩
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff s κ s').2
    (by rw [← h₁, Category.assoc, h₂, h₃])
  have := IsCoCartesianEdge.long_of_triangle hq c.simplex (c.d₂.symm ▸ hs) (c.d₀.symm ▸ hκ)
  rwa [c.d₁] at this

/-- The entry of an arrow that is invertible there is invertible. -/
theorem IsInvertibleEntry.isInvertibleEdge (hq : InnerFibration q) {K : SSet.{u}}
    {c : K ⊗ Δ[1] ⟶ V} (hc : c ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho n k).edge)
    (hcc : ∀ a, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ c)))
    {f : K _⦋1⦌} (hf : IsInvertibleEntry q k ((ι₀ ≫ c).app _ f)) :
    V.IsInvertibleEdge ((ι₁ ≫ c).app _ f) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ V := SSet.yonedaEquiv.symm f ▷ Δ[1] ≫ c
  have face (t : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋2⦌) (i : Fin 3) {x} (h : _ = x) :
      V.δ i (z.app _ t) = z.app _ x :=
    (δ_naturality_apply z i t).symm.trans (congrArg (z.app _) h)
  have h₀ : z.app _ (unitSquareEdge 0 0 1 0).edge = (ι₀ ≫ c).app _ f := by
    refine (yonedaEquiv_ι_comp z 0).symm.trans ?_
    change SSet.yonedaEquiv (ι₀ ≫ z) = _
    rw [ι₀_comp_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h₁ : z.app _ (unitSquareEdge 0 1 1 1).edge = (ι₁ ≫ c).app _ f := by
    refine (yonedaEquiv_ι_comp z 1).symm.trans ?_
    change SSet.yonedaEquiv (ι₁ ≫ z) = _
    rw [ι₁_comp_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have side (i : Fin 2) : z.app _ (unitSquareEdge i 0 i 1 le_rfl (by decide)).edge =
      SSet.yonedaEquiv (lift (SSet.const ((SSet.yonedaEquiv.symm f).app _
        (stdSimplex.obj₀Equiv.symm i))) (𝟙 Δ[1]) ≫ c) := by
    refine (yonedaEquiv_const_comp z i).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← Category.assoc]
    refine congrArg (· ≫ c) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  have hρ (a : K _⦋0⦌) : q.app _ (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ c)) =
      (NFin.rho n k).edge := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hc, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  let s := unitSquareTriangle.{u} 1 0
  let t := unitSquareTriangle.{u} 0 1
  have hd := hf (z.app _ s.simplex) ((face _ 2 s.d₂).trans h₀)
    (by rw [face _ 0 s.d₀, side, hρ]) (by rw [face _ 0 s.d₀, side]; exact hcc _)
  rw [face _ 1 s.d₁] at hd
  have hb := IsCoCartesianEdge.second_of_triangle hq (z.app _ t.simplex)
    (by rw [face _ 2 t.d₂, side]; exact hcc _) (by rw [face _ 1 t.d₁]; exact hd)
  rw [face _ 0 t.d₀, h₁] at hb
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hq (Edge.mk _ rfl rfl) hb ?_
  change NFin.{u}.IsInvertibleEdge (q.app _ ((ι₁ ≫ c).app _ f))
  rw [← NatTrans.comp_app_apply, Category.assoc, hc, ι₁_snd_assoc, const_comp,
    InfinityCat.const_app_one]
  exact isInvertibleEdge_σ _

section Members

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1}.obj K ⟶ CatInfty.{u})

/-- The fibres of the elements of a diagram are its infinity-categories, with its functors. -/
theorem catElements.exists_isEquivalence_fibre :
    ∃ β : ∀ s : K _⦋0⦌, (fibre (catElements.proj p) s : SSet.{u}) ⟶
        (CatInfty.obj (p.app _ ⟨s⟩)).obj,
      (∀ s, IsEquivalence (β s)) ∧ ∀ {s t : K _⦋0⦌} (e : Edge s t)
        (F : (fibre (catElements.proj p) s : SSet.{u}) ⟶ fibre (catElements.proj p) t),
          IsAssociatedFunctor (catElements.proj p) e F → AreNaturallyEquivalent
            (F ≫ β t) (β s ≫ (CatInfty.functor (e.ulift.map p)).hom) := by
  choose h₀ h₁ β hβ hβ' using fun s : K _⦋0⦌ => isEquivalence_fibreInclusion p s
  refine ⟨β, fun s => ⟨h₁ s, h₀ s, _, (hβ' s).symm, (hβ s).symm⟩, fun {s t} e F hF => ?_⟩
  have hQ : Quasicategory (CatInfty.obj (p.app _ ⟨t⟩)).obj := (CatInfty.obj _).property
  have a₁ := ((hβ' s).comp_right (F ≫ β t)).symm
  have a₂ := ((areNaturallyEquivalent_fibreInclusion_comp_associated p e F hF).comp_left
    (β s)).comp_right (β t)
  have a₃ := (((hβ t).comp_left (β s ≫ (CatInfty.functor (e.ulift.map p)).hom))).symm
  simp only [Category.assoc, Category.id_comp, Category.comp_id] at a₁ a₂ a₃
  exact (a₁.trans a₂).trans a₃

/-- **The members of a restricted family of elements** are the infinity-categories of the diagram,
and their functors are its functors. -/
theorem catElements.exists_isEquivalence_fibreQCat {P : Type u} [Category.{u} P]
    (g : nerve P ⟶ K) [InnerFibration (pullback.snd (catElements.proj p) g)] :
    ∃ ψ : ∀ a : P, fibreQCat (pullback.snd (catElements.proj p) g) a ⟶
        CatInfty.obj (p.app _ ⟨g.app _ (nerveEquiv.symm a)⟩),
      (∀ a, IsEquivalence (ψ a).hom) ∧ ∀ {a b : P} {f : a ⟶ b}
        (t : Transport (pullback.snd (catElements.proj p) g) f), AreNaturallyEquivalent
          (t.functor.hom ≫ (ψ b).hom)
          ((ψ a).hom ≫ (CatInfty.functor (((nerve.edgeMk f).map g).ulift.map p)).hom) := by
  have hp := isCoCartesianFibration_catElementsProj p
  have := hp.1
  have sq := IsPullback.of_hasPullback (catElements.proj p) g
  let α (a : P) := fibreIsoOfIsPullback sq (nerveEquiv.symm a)
  obtain ⟨β, hβ, hF⟩ := catElements.exists_isEquivalence_fibre p
  refine ⟨fun a => ObjectProperty.homMk ((α a).hom ≫ β _), fun a => ?_, fun {a b f} t => ?_⟩
  · have := quasicategory_fibre (pullback.snd (catElements.proj p) g) (nerveEquiv.symm a)
    exact (isEquivalence_of_isIso (α a).hom).comp (hβ _)
  · have h := (hF _ _ (exists_isAssociatedFunctor_app_of_isPullback sq hp (nerve.edgeMk f)
      ((nerve.edgeMk f).map g) rfl (α a) (fibreIsoOfIsPullback_hom_ι sq _) (α b)
      (fibreIsoOfIsPullback_hom_ι sq _) rfl rfl (F := t.functor.hom)
      ⟨t.homotopy, t.isCoCartesian, t.ι₀_homotopy, t.ι₁_homotopy⟩)).comp_left (α a).hom
    have e {A A' B B' C : SSet.{u}} (i : A ≅ A') (x : A ⟶ B) (y : B ⟶ B') (z : B' ⟶ C) :
        i.hom ≫ (i.inv ≫ x ≫ y) ≫ z = x ≫ y ≫ z := by simp
    exact (congrArg (AreNaturallyEquivalent · _) (e (α a) t.functor.hom (α b).hom _)).mp h

end Members

end InfinityCat

namespace Supplements.PrLModel

open InfinityCat

variable (S : PrLModel)

/-- The objects of families of presentable infinity-categories, over these families. -/
abbrev familyObjectsProj : catElements S.categories ⟶ S.V :=
  catElements.proj S.categories

/-- The objects of families form a family of infinity-categories. -/
theorem isCoCartesianFibration_familyObjectsProj : IsCoCartesianFibration S.familyObjectsProj :=
  isCoCartesianFibration_catElementsProj _

variable {n : ℕ}

/-- **The objects over a word are a product.** -/
theorem isEquivalence_pi_lift {x : S.V _⦋0⦌} (hx : S.proj.app _ x = NFin.pt n)
    {y : Fin n → S.V _⦋0⦌} {e : ∀ j, Edge x (y j)}
    (he : ∀ j, S.proj.app _ (e j).edge = (NFin.rho n j).edge ∧ IsCoCartesianEdge S.proj (e j).edge)
    {R : ∀ j, (fibre S.familyObjectsProj x : SSet.{1}) ⟶ fibre S.familyObjectsProj (y j)}
    (hR : ∀ j, IsAssociatedFunctor S.familyObjectsProj (e j) (R j)) :
    IsEquivalence (Pi.lift R) := by
  have h := PrLTensor.isEquivalence_pi_lift (x := S.toPrL.app _ ⟨x⟩)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app S.comp_proj _) _).trans
      (congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) hx)) (e := fun j => (e j).ulift.map S.toPrL)
    fun j => ⟨(S.proj_toPrL (e j)).trans ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩)
      (he j).1).trans (PrLTensor.ofULift_rho n j)), S.isCoCartesianEdge_toPrL (he j).2⟩
  exact isEquivalence_pi_lift_of_squares (isEquivalence_fibreInclusion S.categories x)
    (fun j => isEquivalence_fibreInclusion S.categories (y j)) h fun j =>
      areNaturallyEquivalent_fibreInclusion_comp_associated S.categories (e j) (R j) (hR j)

variable {P : Type 1} [Category.{1} P] [Quiver.IsThin P] {g : nerve P ⟶ S.V}
  {i j k l : P} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l} {bottom : k ⟶ l}

/-- **A square of families preserves cartesian arrows** if in each entry two opposite sides are
invertible. -/
theorem preservesCartesianAlong
    (h₁ : S.proj.app _ (g.app _ (nerve.edgeMk top).edge) = NFin.{1}.σ 0 (NFin.pt n))
    (h₂ : S.proj.app _ (g.app _ (nerve.edgeMk left).edge) = NFin.{1}.σ 0 (NFin.pt n))
    (h₃ : S.proj.app _ (g.app _ (nerve.edgeMk right).edge) = NFin.{1}.σ 0 (NFin.pt n))
    (h₄ : S.proj.app _ (g.app _ (nerve.edgeMk bottom).edge) = NFin.{1}.σ 0 (NFin.pt n))
    (h : ∀ m : Fin n, (IsInvertibleEntry S.proj m (g.app _ (nerve.edgeMk top).edge) ∧
        IsInvertibleEntry S.proj m (g.app _ (nerve.edgeMk bottom).edge)) ∨
      (IsInvertibleEntry S.proj m (g.app _ (nerve.edgeMk left).edge) ∧
        IsInvertibleEntry S.proj m (g.app _ (nerve.edgeMk right).edge))) :
    (indexFunctor (pullback.snd S.familyObjectsProj g)).PreservesCartesianAlong top left right
      bottom := by
  have hS := S.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V := have := hS.1; quasicategory_of_innerFibration S.proj
  -- the square as a functor
  let o (a : SquareCorner.{1}) : P := ![![i, k], ![j, l]] a.down.1 a.down.2
  have ho {a b : SquareCorner.{1}} (f : a ⟶ b) : Nonempty (o a ⟶ o b) := by
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    have hf : a₁ ≤ b₁ ∧ a₂ ≤ b₂ := leOfHom f
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      first
        | exact absurd hf (by decide)
        | exact ⟨𝟙 _⟩
        | exact ⟨top⟩
        | exact ⟨left⟩
        | exact ⟨right⟩
        | exact ⟨bottom⟩
        | exact ⟨top ≫ right⟩
  let m : SquareCorner.{1} ⥤ P :=
    { obj := o
      map := fun f => (ho f).some
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  let top' := cornerLe.{1} (i := 0) (j := 0) (k := 1) (l := 0)
  let left' := cornerLe.{1} (i := 0) (j := 0) (k := 0) (l := 1)
  let right' := cornerLe.{1} (i := 1) (j := 0) (k := 1) (l := 1)
  let bottom' := cornerLe.{1} (i := 0) (j := 1) (k := 1) (l := 1)
  have e₁ : (m.map top' : i ⟶ j) = top := Subsingleton.elim _ _
  have e₂ : (m.map left' : i ⟶ k) = left := Subsingleton.elim _ _
  have e₃ : (m.map right' : j ⟶ l) = right := Subsingleton.elim _ _
  have e₄ : (m.map bottom' : k ⟶ l) = bottom := Subsingleton.elim _ _
  have hm {a b : SquareCorner.{1}} (f : a ⟶ b) : (nerveMap m ≫ g).app _ (nerve.edgeMk f).edge =
      g.app _ (nerve.edgeMk (m.map f)).edge :=
    congrArg (g.app _) (CategoryTheory.nerveMap_app_mk₁ m f)
  have m₁ : (nerveMap m ≫ g).app _ (nerve.edgeMk top').edge = g.app _ (nerve.edgeMk top).edge :=
    (hm top').trans (congrArg (fun f : i ⟶ j => g.app _ (nerve.edgeMk f).edge) e₁)
  have m₂ : (nerveMap m ≫ g).app _ (nerve.edgeMk left').edge = g.app _ (nerve.edgeMk left).edge :=
    (hm left').trans (congrArg (fun f : i ⟶ k => g.app _ (nerve.edgeMk f).edge) e₂)
  have m₃ : (nerveMap m ≫ g).app _ (nerve.edgeMk right').edge =
      g.app _ (nerve.edgeMk right).edge :=
    (hm right').trans (congrArg (fun f : j ⟶ l => g.app _ (nerve.edgeMk f).edge) e₃)
  have m₄ : (nerveMap m ≫ g).app _ (nerve.edgeMk bottom').edge =
      g.app _ (nerve.edgeMk bottom).edge :=
    (hm bottom').trans (congrArg (fun f : k ⟶ l => g.app _ (nerve.edgeMk f).edge) e₄)
  -- it consists of families of length `n`
  have hc : (nerveMap m ≫ g) ≫ S.proj = SSet.const (NFin.pt n) := by
    refine (cancel_epi (prodStdSimplex.isoNerve.{1} 1 1).hom).1 ?_
    have key {a b c d : Fin 2} (hac : a ≤ c) (hbd : b ≤ d)
        (hx : S.proj.app _ ((nerveMap m ≫ g).app _ (nerve.edgeMk (cornerLe.{1} hac hbd)).edge) =
          NFin.{1}.σ 0 (NFin.pt n)) :
        ((prodStdSimplex.isoNerve.{1} 1 1).hom ≫ (nerveMap m ≫ g) ≫ S.proj).app _
            (unitSquareEdge a b c d hac hbd).edge =
          ((prodStdSimplex.isoNerve.{1} 1 1).hom ≫ SSet.const (NFin.pt n)).app _
            (unitSquareEdge a b c d hac hbd).edge :=
      ((congrArg (fun x => S.proj.app _ ((nerveMap m ≫ g).app _ x))
        (isoNerve_unitSquareEdge a b c d hac hbd)).trans hx).trans
          (InfinityCat.const_app_one _ _).symm
    exact nerve_square_ext (key _ _ (by rw [m₁, h₁])) (key _ _ (by rw [m₃, h₃]))
      (key _ _ (by rw [m₂, h₂])) (key _ _ (by rw [m₄, h₄]))
  -- the entries
  choose c hcp hc₀ hcc using fun a : Fin n => hS.exists_coCartesian_homotopy (nerveMap m ≫ g)
    (snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho n a).edge) (by
      rw [hc, ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, (NFin.rho n a).src_eq])
  have inv (a : Fin n) {x y : SquareCorner.{1}} (f : x ⟶ y)
      (hf : IsInvertibleEntry S.proj a ((nerveMap m ≫ g).app _ (nerve.edgeMk f).edge)) :
      S.V.IsInvertibleEdge ((ι₁ ≫ c a).app _ (nerve.edgeMk f).edge) :=
    IsInvertibleEntry.isInvertibleEdge hS.1 (hcp a) (hcc a) ((hc₀ a).symm ▸ hf)
  have key := preservesCartesianAlong_of_components S.isCoCartesianFibration_familyObjectsProj hc₀
    (fun x => ?_) (top := top') (left := left') (right := right') (bottom := bottom')
    (Subsingleton.elim _ _) fun a => (h a).imp
      (fun h => ⟨inv a top' (m₁ ▸ h.1), inv a bottom' (m₄ ▸ h.2)⟩)
      fun h => ⟨inv a left' (m₂ ▸ h.1), inv a right' (m₃ ▸ h.2)⟩
  · change (indexFunctor (pullback.snd S.familyObjectsProj g)).PreservesCartesianAlong
      (m.map top' : i ⟶ j) (m.map left' : i ⟶ k) (m.map right' : j ⟶ l) (m.map bottom' : k ⟶ l)
      at key
    rwa [e₁, e₂, e₃, e₄] at key
  -- the objects over the corners
  let e a : Edge ((nerveMap m ≫ g).app _ x) ((ι₁ ≫ c a).app _ x) :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c a))
      (by rw [δ_one_component, hc₀]) (δ_zero_component _ _)
  choose R hR using fun a => IsAssociatedFunctor.exists_of_isCoCartesianFibration
    S.isCoCartesianFibration_familyObjectsProj (e a)
  refine ⟨R, fun a => ⟨e a, rfl, hR a⟩, S.isEquivalence_pi_lift ?_ (e := e)
    (fun a => ⟨?_, hcc a x⟩) hR⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hc _) x).trans
      (InfinityCat.const_app_vertex _ _)
  · change S.proj.app _ (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hcp, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]

end Supplements.PrLModel

end
