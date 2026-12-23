import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.Models.TypeProductsTotal
import Canon.Lemmas.FurtherTheory.SetCentres.Segal
import Canon.Lemmas.FurtherTheory.SetCentres.Slices

/-!
# Transformations of families of sets from maps of their products

A family of sets has the product of its members as total set.  A map to the families of sets with
the cartesian product is determined by the total sets, as far as the members are not empty: a
transformation between two such maps over pointed finite sets is a natural family of maps of the
total sets whose components only depend on one member.

## Main definitions and results

* `FurtherTheory.SetCentres.total`: the total set, with
  `FurtherTheory.SetCentres.bijective_total`: it turns splittings into products.
* `FurtherTheory.SetCentres.exists_cylinder_of_total`: the transformations.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FurtherTheory.SetCentres

/-- The product of all members of a family of types. -/
def total : TypeProd ⥤ Type where
  obj X := ∀ i, X.mem i
  map f := ↾fun x j => f.map j fun i _ => x i

/-- Morphisms out of a family of types whose maps out of the products over the fibres are
bijections, such that each member of the family is kept by exactly one of them, make its total set
the product of the total sets of their targets. -/
theorem bijective_total {κ : Type} {X : TypeProd} {Y : κ → TypeProd} (f : ∀ k, X ⟶ Y k)
    (hf : ∀ k j, Function.Bijective ((f k).map j)) (h : ∀ i, ∃! k, (f k).index i ≠ none) :
    Function.Bijective fun (x : total.obj X) k => total.map (f k) x := by
  refine ⟨fun x x' hx => funext fun i => ?_, fun y => ?_⟩
  · obtain ⟨k, hk, -⟩ := h i
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hk
    have := (hf k j).1 (congrFun (congrFun hx k) j)
    exact congrFun (congrFun this i) hj
  · have h' : ∀ i, ∃ k j, (f k).index i = some j := fun i => by
      obtain ⟨k, hk, -⟩ := h i
      exact ⟨k, Option.ne_none_iff_exists'.1 hk⟩
    choose k j hj using h'
    choose g hg using fun k j => (hf k j).2
    refine ⟨fun i => g (k i) (j i) (y (k i) (j i)) i (hj i), funext fun l => funext fun b => ?_⟩
    refine Eq.trans (congrArg ((f l).map b) (funext fun i => funext fun hi => ?_)) (hg l b (y l b))
    obtain rfl : k i = l := (h i).unique (by rw [hj i]; exact Option.some_ne_none _)
      (by rw [hi]; exact Option.some_ne_none _)
    obtain rfl : j i = b := Option.some.inj ((hj i).symm.trans hi)
    rfl

/-- Morphisms out of a family of nonempty types are determined by their maps of index sets and of
total sets. -/
theorem hom_ext_total {X Y : TypeProd} (hX : ∀ i, Nonempty (X.mem i)) {f g : X ⟶ Y}
    (h : f.index = g.index) (h' : total.map f = total.map g) : f = g := by
  classical
  refine TypeProd.hom_ext h fun j x => ?_
  let x' : total.obj X := fun i => if hi : f.index i = some j then x i hi else (hX i).some
  have hx : ∀ i (hi : f.index i = some j), x' i = x i hi := fun i hi => dif_pos hi
  have h₁ : f.map j x = f.map j fun i _ => x' i :=
    congrArg (f.map j) (funext fun i => funext fun hi => (hx i hi).symm)
  refine h₁.trans ((congrFun (congrArg (fun t : total.obj X ⟶ total.obj Y => t x') h') j).trans ?_)
  exact congrArg (g.map j) (funext fun i => funext fun hi => hx i (by rw [h]; exact hi))

/-- A map of total sets whose components only depend on one member comes from a morphism over an
identity of the index sets. -/
theorem exists_hom_of_total {X Y : TypeProd} (hX : ∀ i, Nonempty (X.mem i))
    (h : TypeProd.index.obj X = TypeProd.index.obj Y) (T : total.obj X ⟶ total.obj Y)
    (hT : TypeProd.IsLocal (X := X.mem) (Y := Y.mem) (eqToHom h) T) :
    ∃ f : X ⟶ Y, TypeProd.index.map f = eqToHom h ∧ total.map f = T := by
  obtain ⟨m, X⟩ := X
  obtain ⟨m', Y⟩ := Y
  obtain rfl : m = m' := congrArg ULift.down h
  let : ∀ i, Zero (X i) := fun i => ⟨(hX i).some⟩
  refine ⟨TypeProd.ofTotal (eqToHom h) T, rfl, ?_⟩
  ext x
  refine funext fun j => hT j _ x fun i hi => ?_
  exact TypeProd.extend_of_eq (X := X) _ hi

section Slices

variable {T : SSet.{1}} {J : Type 1} [Category.{0} J] {Φ Ψ : T ⊗ nerve J ⟶ nerve TypeProd}

/-- Two maps with the same composite to pointed finite sets have the same index sets. -/
theorem index_obj_eq (h : Φ ≫ TypeProd.proj = Ψ ≫ TypeProd.proj) (t : T _⦋0⦌) (j : J) :
    TypeProd.index.obj ((slice Φ t).obj j) = TypeProd.index.obj ((slice Ψ t).obj j) :=
  congrArg (fun φ : T ⊗ nerve J ⟶ nerve FinPtd.{1} =>
    nerveEquiv (φ.app _ (t, nerveEquiv.symm j))) h

/-- Two maps with the same composite to pointed finite sets have the same maps of index sets. -/
theorem index_map_eq (h : Φ ≫ TypeProd.proj = Ψ ≫ TypeProd.proj) {t t' : T _⦋0⦌} (e : Edge t t')
    {i j : J} (f : i ⟶ j) :
    TypeProd.index.map (pairMap Φ e f) ≫ eqToHom (index_obj_eq h t' j) =
      eqToHom (index_obj_eq h t i) ≫ TypeProd.index.map (pairMap Ψ e f) := by
  have key : ∀ {A B : T ⊗ nerve J ⟶ nerve FinPtd.{1}} (hAB : A = B)
      (h₀ : nerveEquiv (A.app _ (t, nerveEquiv.symm i)) =
        nerveEquiv (B.app _ (t, nerveEquiv.symm i)))
      (h₁ : nerveEquiv (A.app _ (t', nerveEquiv.symm j)) =
        nerveEquiv (B.app _ (t', nerveEquiv.symm j))),
      pairMap A e f ≫ eqToHom h₁ = eqToHom h₀ ≫ pairMap B e f := by
    rintro A _ rfl h₀ h₁
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hΦ : ∀ Φ : T ⊗ nerve J ⟶ nerve TypeProd, pairMap (Φ ≫ nerveMap TypeProd.index) e f =
      TypeProd.index.map (pairMap Φ e f) := fun Φ =>
    homEquiv_map_nerveMap TypeProd.index ((pairEdge e f).map Φ)
  exact (congrArg (· ≫ _) (hΦ Φ).symm).trans ((key h _ _).trans (congrArg (_ ≫ ·) (hΦ Ψ)))

/-- The member of index `i` of the value of `Ψ` at a pair is *detected* when some edge and
morphism out of the pair keep only this member, in a value with one member, and are injective on
it. -/
def Detects (Ψ : T ⊗ nerve J ⟶ nerve TypeProd) (t : T _⦋0⦌) (j : J)
    (i : Fin ((slice Ψ t).obj j).card) : Prop :=
  ∃ (t' : T _⦋0⦌) (e : Edge t t') (j' : J) (f : j ⟶ j'), ((slice Ψ t').obj j').card = 1 ∧
    (∀ i', (pairMap Ψ e f).index i' ≠ none ↔ i' = i) ∧
      ∀ k, Function.Injective ((pairMap Ψ e f).map k)

variable (θ : ∀ t, slice Φ t ⋙ total ⟶ slice Ψ t ⋙ total)
  (hθ : ∀ {t t' : T _⦋0⦌} (e : Edge t t'),
    Functor.whiskerRight (sliceMap Φ e) total ≫ θ t' =
      θ t ≫ Functor.whiskerRight (sliceMap Ψ e) total)

include hθ in
/-- Natural maps of total sets are natural for the morphisms at pairs. -/
theorem total_pairMap {t t' : T _⦋0⦌} (e : Edge t t') {i j : J} (f : i ⟶ j)
    (x : total.obj ((slice Φ t).obj i)) :
    (θ t').app j (total.map (pairMap Φ e f) x) = total.map (pairMap Ψ e f) ((θ t).app i x) := by
  have h₁ := ConcreteCategory.congr_hom (congrArg (fun σ => σ.app j) (hθ e))
    (total.map ((slice Φ t).map f) x)
  have h₂ := ConcreteCategory.congr_hom ((θ t).naturality f) x
  have hΦ : total.map (pairMap Φ e f) x =
      total.map ((sliceMap Φ e).app j) (total.map ((slice Φ t).map f) x) := by
    rw [pairMap_eq]
    rfl
  have hΨ : total.map (pairMap Ψ e f) ((θ t).app i x) =
      total.map ((sliceMap Ψ e).app j) (total.map ((slice Ψ t).map f) ((θ t).app i x)) := by
    rw [pairMap_eq]
    rfl
  rw [hΦ, hΨ]
  exact h₁.trans (congrArg (total.map ((sliceMap Ψ e).app j)) h₂)

include hθ in
/-- Where the members are detected, the components of natural maps of total sets only depend on
the member of the same index. -/
theorem isLocal_of_natural (h : Φ ≫ TypeProd.proj = Ψ ≫ TypeProd.proj) (t : T _⦋0⦌) (j : J)
    (hd : ∀ i, Detects Ψ t j i) :
    TypeProd.IsLocal (X := ((slice Φ t).obj j).mem) (Y := ((slice Ψ t).obj j).mem)
      (eqToHom (index_obj_eq h t j)) ((θ t).app j) := by
  intro i x x' hx
  obtain ⟨t', e, j', f, hcard, hi, hinj⟩ := hd i
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 ((hi i).2 rfl)
  have hc : ((slice Φ t').obj j').card = 1 :=
    (congrArg ULift.down (index_obj_eq h t' j')).trans hcard
  have hsame : total.map (pairMap Φ e f) x = total.map (pairMap Φ e f) x' := by
    refine funext fun k' => ?_
    change (pairMap Φ e f).map k' (fun i _ => x i) = (pairMap Φ e f).map k' fun i _ => x' i
    refine congrArg ((pairMap Φ e f).map k') (funext fun i₀ => funext fun hi₀ => hx i₀ ?_)
    have h₁ : ((pairMap Φ e f).index i₀).bind (eqToHom (index_obj_eq h t' j')) =
        (eqToHom (index_obj_eq h t j) i₀).bind (pairMap Ψ e f).index :=
      congrFun (index_map_eq h e f) i₀
    have h₂ : ∀ (a b : FinPtd.{1}) (hab : a = b) (l : Fin a.card),
        ∃ l', (eqToHom hab : a ⟶ b) l = some l' := by
      rintro a _ rfl l
      exact ⟨l, rfl⟩
    obtain ⟨i', hi'⟩ := h₂ _ _ (index_obj_eq h t j) i₀
    obtain ⟨l, hl⟩ := h₂ _ _ (index_obj_eq h t' j') k'
    have h₃ : (pairMap Ψ e f).index i' ≠ none := fun hn => by
      refine Option.some_ne_none l (hl.symm.trans (Eq.trans ?_ (h₁.trans ?_)))
      · exact (congrArg (fun o => Option.bind o (eqToHom (index_obj_eq h t' j'))) hi₀).symm
      · exact (congrArg (fun o => Option.bind o (pairMap Ψ e f).index) hi').trans hn
    exact hi'.trans (congrArg some ((hi i').1 h₃))
  have h₃ : (pairMap Ψ e f).map k (fun i _ => (θ t).app j x i) =
      (pairMap Ψ e f).map k fun i _ => (θ t).app j x' i :=
    congrFun ((total_pairMap θ hθ e f x).symm.trans ((congrArg ((θ t').app j') hsame).trans
      (total_pairMap θ hθ e f x'))) k
  exact congrFun (congrFun (hinj k h₃) i) hk

/-- Natural maps of total sets, where the members are detected and not empty, come from a
homotopy over pointed finite sets. -/
theorem exists_cylinder_of_total (h : Φ ≫ TypeProd.proj = Ψ ≫ TypeProd.proj)
    (hd : ∀ t j i, Detects Ψ t j i) (hne : ∀ t j i, Nonempty (((slice Φ t).obj j).mem i))
    (θ : ∀ t, slice Φ t ⋙ total ⟶ slice Ψ t ⋙ total)
    (hθ : ∀ {t t' : T _⦋0⦌} (e : Edge t t'),
      Functor.whiskerRight (sliceMap Φ e) total ≫ θ t' =
        θ t ≫ Functor.whiskerRight (sliceMap Ψ e) total) :
    ∃ H : (T ⊗ nerve J) ⊗ Δ[1] ⟶ nerve TypeProd, ∃ (h₀ : ι₀ ≫ H = Φ) (h₁ : ι₁ ≫ H = Ψ),
      H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj ∧
        ∀ t j, total.map (nerve.homEquiv (componentEdge H h₀ h₁ (t, nerveEquiv.symm j))) =
          (θ t).app j := by
  choose φ hφ hφ' using fun t j => exists_hom_of_total (hne t j) (index_obj_eq h t j)
    ((θ t).app j) (isLocal_of_natural θ hθ h t j (hd t j))
  have hnat : ∀ {t t' : T _⦋0⦌} (e : Edge t t') {i j : J} (f : i ⟶ j),
      pairMap Φ e f ≫ φ t' j = φ t i ≫ pairMap Ψ e f := fun {t t'} e {i j} f => by
    refine hom_ext_total (hne t i) ?_ ?_
    · change TypeProd.index.map (pairMap Φ e f ≫ φ t' j) =
        TypeProd.index.map (φ t i ≫ pairMap Ψ e f)
      exact (TypeProd.index.map_comp _ _).trans ((congrArg (_ ≫ ·) (hφ t' j)).trans
        ((index_map_eq h e f).trans ((congrArg (· ≫ _) (hφ t i)).symm.trans
          (TypeProd.index.map_comp _ _).symm)))
    · refine (total.map_comp _ _).trans ((congrArg (_ ≫ ·) (hφ' t' j)).trans
        (Eq.trans ?_ ((congrArg (· ≫ _) (hφ' t i)).symm.trans (total.map_comp _ _).symm)))
      ext x
      exact total_pairMap θ hθ e f x
  obtain ⟨H, h₀, h₁, hH⟩ := exists_cylinder_of_slices (Φ := Φ) (Ψ := Ψ)
    (fun t => { app := φ t, naturality := fun i j f => hnat (Edge.id t) f })
    fun e => NatTrans.ext (funext fun j => hnat e (𝟙 j))
  refine ⟨H, h₀, h₁, cylinder_hom_ext (Y := nerve FinPtd.{1}) ?_ ?_ fun x => ?_,
    fun t j => (congrArg total.map (hH t j)).trans (hφ' t j)⟩
  · exact congrArg (· ≫ TypeProd.proj) h₀
  · exact (congrArg (· ≫ TypeProd.proj) h₁).trans h.symm
  · obtain ⟨t, k⟩ := x
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
    have e₀ : ∀ {a b : FinPtd.{1}} (hab : a = b),
        (ComposableArrows.mk₁ (eqToHom hab) : (nerve FinPtd.{1}) _⦋1⦌) =
          (nerve FinPtd.{1}).σ 0 (nerveEquiv.symm a) := by
      rintro a _ rfl
      exact (nerve.σ₀_mk₀_eq a).symm
    have e₁ : (ComposableArrows.mk₁ (φ t j) : (nerve TypeProd) _⦋1⦌) =
        (homotopyEdge H (t, nerveEquiv.symm j)).edge :=
      (congrArg ComposableArrows.mk₁ (hH t j)).symm.trans
        ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _))
    refine (congrArg (TypeProd.proj.app _) e₁.symm).trans ?_
    refine (nerveMap_app_mk₁ (F := TypeProd.index) (φ t j)).trans ?_
    refine (congrArg ComposableArrows.mk₁ (hφ t j)).trans ((e₀ _).trans ?_)
    have e₂ : nerveEquiv.symm (TypeProd.index.obj ((slice Φ t).obj j)) =
        (Φ ≫ TypeProd.proj).app _ (t, nerveEquiv.symm j) := ComposableArrows.ext₀ rfl
    exact (congrArg ((nerve FinPtd.{1}).σ 0) e₂).trans
      (σ_naturality_apply (Φ ≫ TypeProd.proj) 0 (t, nerveEquiv.symm j)).symm

end Slices

/-- The morphism of a degenerate edge of a nerve is an equality. -/
theorem homEquiv_eq_eqToHom {D : Type 1} [Category.{0} D] {a b : (nerve D) _⦋0⦌}
    (e : (nerve D).Edge a b) {z : (nerve D) _⦋0⦌} (h : e.edge = (nerve D).σ 0 z) :
    ∃ h' : nerveEquiv a = nerveEquiv b, nerve.homEquiv e = eqToHom h' := by
  obtain rfl : a = z := e.src_eq.symm.trans ((congrArg ((nerve D).δ 1) h).trans
    (SSet.δ_comp_σ_succ_apply (i := 0) z))
  obtain rfl : b = a := e.tgt_eq.symm.trans ((congrArg ((nerve D).δ 0) h).trans
    (SSet.δ_comp_σ_self_apply (i := 0) a))
  exact ⟨rfl, (congrArg nerve.homEquiv (Edge.ext h : e = Edge.id b)).trans (nerve.homEquiv_id b)⟩

/-- The components of a homotopy over pointed finite sets keep the indices. -/
theorem index_componentEdge {X : SSet.{1}} {Φ Ψ : X ⟶ nerve TypeProd}
    {H : X ⊗ Δ[1] ⟶ nerve TypeProd} (h₀ : ι₀ ≫ H = Φ) (h₁ : ι₁ ≫ H = Ψ)
    (hH : H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj) (x : X _⦋0⦌) :
    ∃ h, TypeProd.index.map (nerve.homEquiv (componentEdge H h₀ h₁ x)) = eqToHom h := by
  obtain ⟨h, hh⟩ := homEquiv_eq_eqToHom (D := FinPtd.{1})
    ((componentEdge H h₀ h₁ x).map (nerveMap TypeProd.index)) (z := (Φ ≫ TypeProd.proj).app _ x)
    ((congrArg (fun φ : X ⊗ Δ[1] ⟶ nerve FinPtd.{1} =>
      φ.app _ (X.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))) hH).trans
        (σ_naturality_apply (Φ ≫ TypeProd.proj) 0 x))
  exact ⟨h, (homEquiv_map_nerveMap TypeProd.index _).symm.trans hh⟩

end FurtherTheory.SetCentres

end
