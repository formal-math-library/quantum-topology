/-
Actions in sets as functors to sets.
-/
import Canon.Lemmas.FurtherNotions.SetEndomorphisms.ActingMaps
import Canon.Models.FurtherTheory.SetCentres.SmashSlices

/-!
# Actions in sets as functors to sets

A map on small families and the nerve of a category `K` to the families of types is determined by
the functor of its total sets, and a natural map of these functors comes from a homotopy.

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.totals Φ`: the functor of total sets.
* `FurtherNotions.SetEndomorphisms.exists_cylinder`, `FurtherNotions.SetEndomorphisms.cylinder_ext`: natural
  maps of the total sets and homotopies.
-/

open CategoryTheory CategoryTheory.Prod SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

section Total

/-- Two morphisms of families of types that keep complementary members, with bijective maps, make
the total set the product of their total sets. -/
theorem bijective_total_pair {X Y Z : TypeProd} (f : X ⟶ Y) (g : X ⟶ Z)
    (hf : ∀ j, Function.Bijective (f.map j)) (hg : ∀ j, Function.Bijective (g.map j))
    (h : ∀ i, f.index i = none ↔ g.index i ≠ none) :
    Function.Bijective fun x => (total.map f x, total.map g x) := by
  have key := bijective_total (κ := Bool) (X := X) (Y := fun b => Bool.rec Z Y b)
    (fun b => Bool.rec g f b) (fun b => by cases b; exacts [hg, hf]) fun i => by
      by_cases hi : g.index i = none
      · refine ⟨true, fun h' => (h i).1 h' hi, fun b hb => ?_⟩
        cases b
        exacts [absurd hi hb, rfl]
      · refine ⟨false, hi, fun b hb => ?_⟩
        cases b
        exacts [rfl, absurd ((h i).2 hi) hb]
  refine ⟨fun x y hxy => key.1 (funext fun b => ?_), fun y => ?_⟩
  · cases b
    exacts [congrArg Prod.snd hxy, congrArg Prod.fst hxy]
  · obtain ⟨x, hx⟩ := key.2 fun b => Bool.rec y.2 y.1 b
    exact ⟨x, Prod.ext (congrFun hx true) (congrFun hx false)⟩

variable {X Y : TypeProd} {f : X ⟶ Y}

/-- A morphism of families of types with surjective maps is surjective on total sets. -/
theorem surjective_total (hf : ∀ j, Function.Surjective (f.map j)) (hX : Nonempty (total.obj X)) :
    Function.Surjective (total.map f) := fun y => by
  classical
  choose g hg using hf
  obtain ⟨x⟩ := hX
  refine ⟨fun i => if h : ∃ j, f.index i = some j then g h.choose (y h.choose) i h.choose_spec
    else x i, funext fun j => Eq.trans (congrArg (f.map j) (funext fun i => funext fun hi => ?_))
      (hg j (y j))⟩
  have h : ∃ j, f.index i = some j := ⟨j, hi⟩
  have key : ∀ j' (h' : f.index i = some j') (_ : j' = j), g j' (y j') i h' = g j (y j) i hi := by
    rintro _ _ rfl
    rfl
  exact (dif_pos h).trans (key _ _ (Option.some.inj (h.choose_spec.symm.trans hi)))

/-- A morphism of families of types that keeps all members, with injective maps, is injective on
total sets. -/
theorem injective_total (hf : ∀ j, Function.Injective (f.map j)) (h : ∀ i, f.index i ≠ none) :
    Function.Injective (total.map f) := fun x y hxy => funext fun i => by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (h i)
  exact congrFun (congrFun (hf j (congrFun hxy j)) i) hj

/-- A morphism of families of types that keeps no member is constant on total sets. -/
theorem total_map_eq_of_null (h : ∀ i, f.index i = none) (x y : total.obj X) :
    total.map f x = total.map f y :=
  funext fun j => congrArg (f.map j) (funext fun i => funext fun hi =>
    absurd ((h i).symm.trans hi).symm (Option.some_ne_none j))

end Total

variable {K : Type 1} [Category.{0} K]

/-- The total sets of a map of two variables, small families and the objects of `K`. -/
def totals (Φ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd) : SmallFamily.{1} × K ⥤ Type where
  obj x := total.obj ((slice Φ (nerveEquiv.symm x.1)).obj x.2)
  map f := total.map (pairMap Φ (nerve.edgeMk f.1) f.2)
  map_id x := by
    refine (congrArg total.map ?_).trans (total.map_id _)
    refine (congrArg (fun e => pairMap Φ e (𝟙 x.2)) (nerve.edgeMk_id x.1)).trans ?_
    exact (slice Φ (nerveEquiv.symm x.1)).map_id x.2
  map_comp {x y z} f g := by
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff f.1 g.1 (f.1 ≫ g.1)).2 rfl
    exact (congrArg total.map (pairMap_comp Φ s f.2 g.2).symm).trans (total.map_comp _ _)

variable {Φ Ψ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd}

/-- Natural maps of total sets, where the members are detected and not empty, come from a homotopy
over pointed finite sets. -/
theorem exists_cylinder (h : Φ ≫ TypeProd.proj = Ψ ≫ TypeProd.proj) (hd : ∀ t j i, Detects Ψ t j i)
    (hne : ∀ t j i, Nonempty (((slice Φ t).obj j).mem i)) (θ : totals Φ ⟶ totals Ψ) :
    ∃ H : (nerve SmallFamily.{1} ⊗ nerve K) ⊗ Δ[1] ⟶ nerve TypeProd,
      ∃ (h₀ : ι₀ ≫ H = Φ) (h₁ : ι₁ ≫ H = Ψ), H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj ∧
        ∀ s k, total.map (nerve.homEquiv (componentEdge H h₀ h₁
          (nerveEquiv.symm s, nerveEquiv.symm k))) = θ.app (s, k) := by
  let σ (s : SmallFamily.{1}) :
      slice Φ (nerveEquiv.symm s) ⋙ total ⟶ slice Ψ (nerveEquiv.symm s) ⋙ total :=
    { app := fun k => θ.app (s, k)
      naturality := fun k l f => by
        have h := θ.naturality (𝟙 s ×ₘ f)
        have e : ∀ Φ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd,
            (totals Φ).map (𝟙 s ×ₘ f) = total.map ((slice Φ (nerveEquiv.symm s)).map f) :=
          fun Φ => congrArg (fun e => total.map (pairMap Φ e f)) (nerve.edgeMk_id s)
        rwa [e, e] at h }
  let τ : ∀ t : (nerve SmallFamily.{1}) _⦋0⦌, slice Φ t ⋙ total ⟶ slice Ψ t ⋙ total :=
    Equiv.piCongrLeft _ nerveEquiv.symm σ
  have hτ (s) (k) : (τ (nerveEquiv.symm s)).app k = (σ s).app k := by
    have h : τ (nerveEquiv.symm s) = σ s :=
      Equiv.piCongrLeft_apply_apply (fun t : (nerve SmallFamily.{1}) _⦋0⦌ =>
        slice Φ t ⋙ total ⟶ slice Ψ t ⋙ total) nerveEquiv.symm σ s
    rw [h]
  obtain ⟨H, h₀, h₁, hH, hc⟩ := exists_cylinder_of_total h hd hne τ fun {t t'} e => by
    obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨s', rfl⟩ := nerveEquiv.symm.surjective t'
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    refine NatTrans.ext (funext fun k => ?_)
    exact (congrArg (_ ≫ ·) (hτ s' k)).trans ((θ.naturality (g ×ₘ 𝟙 k)).trans
      (congrArg (· ≫ _) (hτ s k)).symm)
  exact ⟨H, h₀, h₁, hH, fun s k => (hc _ k).trans (hτ s k)⟩

/-- The natural map of total sets of a homotopy. -/
def totalsMap {H : (nerve SmallFamily.{1} ⊗ nerve K) ⊗ Δ[1] ⟶ nerve TypeProd} (h₀ : ι₀ ≫ H = Φ)
    (h₁ : ι₁ ≫ H = Ψ) : totals Φ ⟶ totals Ψ where
  app x := total.map (nerve.homEquiv (componentEdge H h₀ h₁
    (nerveEquiv.symm x.1, nerveEquiv.symm x.2)))
  naturality _ _ f := (total.map_comp _ _).symm.trans
    ((congrArg total.map (homEquiv_map_comp_componentEdge H h₀ h₁
      (pairEdge (nerve.edgeMk f.1) f.2))).trans (total.map_comp _ _))

/-- A homotopy over pointed finite sets is determined by the natural map of total sets. -/
theorem cylinder_ext (hne : ∀ t j i, Nonempty (((slice Φ t).obj j).mem i))
    {H H' : (nerve SmallFamily.{1} ⊗ nerve K) ⊗ Δ[1] ⟶ nerve TypeProd} (h₀ : ι₀ ≫ H = Φ)
    (h₁ : ι₁ ≫ H = Ψ) (h₀' : ι₀ ≫ H' = Φ) (h₁' : ι₁ ≫ H' = Ψ)
    (hH : H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj)
    (hH' : H' ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj)
    (h : totalsMap h₀ h₁ = totalsMap h₀' h₁') : H = H' := by
  refine cylinder_hom_ext (h₀.trans h₀'.symm) (h₁.trans h₁'.symm) fun x => ?_
  obtain ⟨t, j⟩ := x
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective j
  obtain ⟨i, hi⟩ := index_componentEdge h₀ h₁ hH (nerveEquiv.symm s, nerveEquiv.symm k)
  obtain ⟨i', hi'⟩ := index_componentEdge h₀' h₁' hH' (nerveEquiv.symm s, nerveEquiv.symm k)
  exact congrArg Edge.edge (nerve.homEquiv.injective (hom_ext_total (hne _ k) (hi.trans hi'.symm)
    (congrArg (fun θ => θ.app (s, k)) h)))

end FurtherNotions.SetEndomorphisms

end
