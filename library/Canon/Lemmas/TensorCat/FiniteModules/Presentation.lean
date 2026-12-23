/-
Presentations of finitely generated modules by free modules, and the extension of natural
transformations from the ring to all finitely generated modules.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Natural transformations between functors on finitely generated modules

Over a Noetherian ring `R` every finitely generated module is the cokernel of a morphism
between free modules of finite rank (`exists_presentation`). A right exact additive functor
`G` on `FGModuleCat R` is therefore determined by what it does on the module `R` and its
endomorphisms. This file proves the morphism part of the Eilenberg–Watts theorem in this
form, for an arbitrary preadditive target category:

* `natTrans_ext_of_app_ring`: a natural transformation out of `G` is determined by its
  component at `R`;
* `exists_natTrans_of_commute`: a map `G R ⟶ G' R` that commutes with the endomorphisms of
  `R` extends to a natural transformation `G ⟶ G'`, for `G'` additive.

Both hold with a module isomorphic to `R` in place of `R` (`natTrans_ext_of_app_iso`,
`exists_natTrans_of_commute_iso`); the endomorphisms of `R` are the right multiplications
(`eq_mulRight`).

Cokernels in `FGModuleCat R` are described by exact pairs of linear maps
(`nonempty_isColimit_of_surjective`, `exact_of_isColimit`), which gives a criterion for an
additive functor between such categories to preserve finite colimits
(`preservesFiniteColimits_of_exact`).
-/

open CategoryTheory CategoryTheory.Limits

universe v v' v₂ u₂ u u'

namespace TensorCat.FiniteModules

section Cokernel

variable {R : Type u} [Ring R]

/-- A surjective morphism `p` of finitely generated modules whose kernel lies in the range
of `r` is a cokernel of `r` in the category of finitely generated modules. -/
theorem nonempty_isColimit_of_surjective {X Y Z : FGModuleCat.{v} R} (r : X ⟶ Y) (p : Y ⟶ Z)
    (w : r ≫ p = 0) (hp : Function.Surjective p.hom.hom)
    (hker : LinearMap.ker p.hom.hom ≤ LinearMap.range r.hom.hom) :
    Nonempty (IsColimit (CokernelCofork.ofπ p w)) := by
  have key : ∀ {W : FGModuleCat.{v} R} (g : Y ⟶ W), r ≫ g = 0 →
      LinearMap.ker p.hom.hom ≤ LinearMap.ker g.hom.hom := by
    intro W g hg y hy
    obtain ⟨x, rfl⟩ := hker hy
    rw [hom_eq_zero_iff] at hg
    exact LinearMap.congr_fun hg x
  refine ⟨CokernelCofork.IsColimit.ofπ _ _
    (fun {W} g hg => FGModuleCat.ofHom
      (((LinearMap.ker p.hom.hom).liftQ g.hom.hom (key g hg)) ∘ₗ
        (p.hom.hom.quotKerEquivOfSurjective hp).symm.toLinearMap)) ?_ ?_⟩
  · intro W g hg
    refine FGModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    change ((LinearMap.ker p.hom.hom).liftQ g.hom.hom (key g hg))
      ((p.hom.hom.quotKerEquivOfSurjective hp).symm (p.hom.hom y)) = g.hom.hom y
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  · intro W g hg m hm
    subst hm
    refine FGModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨y, rfl⟩ := hp z
    change m.hom.hom (p.hom.hom y) =
      ((LinearMap.ker p.hom.hom).liftQ (p ≫ m).hom.hom (key (p ≫ m) hg))
        ((p.hom.hom.quotKerEquivOfSurjective hp).symm (p.hom.hom y))
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl

end Cokernel

section Free

variable (R : Type v) [Ring R]

/-- The free module of rank `n`, as a finitely generated module. -/
abbrev freeObj (n : ℕ) : FGModuleCat.{v} R := FGModuleCat.of R (Fin n → R)

/-- The inclusion of the `i`-th coordinate into the free module of rank `n`. -/
abbrev freeι (n : ℕ) (i : Fin n) : FGModuleCat.of R R ⟶ freeObj R n :=
  FGModuleCat.ofHom (LinearMap.single R (fun _ : Fin n => R) i)

/-- The `i`-th coordinate of the free module of rank `n`. -/
abbrev freeπ (n : ℕ) (i : Fin n) : freeObj R n ⟶ FGModuleCat.of R R :=
  FGModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin n => R) i)

/-- A coordinate inclusion followed by the same coordinate is the identity. -/
theorem freeι_π_self (n : ℕ) (i : Fin n) : freeι R n i ≫ freeπ R n i = 𝟙 _ := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (Pi.single i (x : R) : Fin n → R) i = x
  rw [Pi.single_eq_same]

/-- The coordinates and coordinate inclusions of a free module of finite rank decompose its
identity. -/
theorem free_total (n : ℕ) : ∑ i, freeπ R n i ≫ freeι R n i = 𝟙 (freeObj R n) := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [sum_hom_apply]
  change ∑ i, (Pi.single i (x i) : Fin n → R) = x
  exact Finset.univ_sum_single x

/-- A free module of finite rank is a projective object: morphisms out of it lift along
epimorphisms. -/
theorem exists_lift_free {n : ℕ} {X Y : FGModuleCat.{v} R} (g : freeObj R n ⟶ X) (p : Y ⟶ X)
    [Epi p] : ∃ l : freeObj R n ⟶ Y, l ≫ p = g := by
  have : Projective (freeObj R n) := projective_of_module_projective _
  exact ⟨Projective.factorThru g p, Projective.factorThru_comp g p⟩

/-- Over a Noetherian ring every finitely generated module is the cokernel of a morphism
between free modules of finite rank. -/
theorem exists_presentation [IsNoetherianRing R] (X : FGModuleCat.{v} R) :
    ∃ (n m : ℕ) (r : freeObj R m ⟶ freeObj R n) (p : freeObj R n ⟶ X) (w : r ≫ p = 0),
      Epi p ∧ Nonempty (IsColimit (CokernelCofork.ofπ p w)) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R X
  have hN : IsNoetherian R (Fin n → R) := isNoetherian_of_isNoetherianRing_of_finite R _
  have hK : Module.Finite R (LinearMap.ker p) :=
    Module.Finite.iff_fg.2 (IsNoetherian.noetherian _)
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' R (LinearMap.ker p)
  have w : FGModuleCat.ofHom ((LinearMap.ker p).subtype ∘ₗ q) ≫ FGModuleCat.ofHom p = 0 := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (q x).2
  refine ⟨n, m, FGModuleCat.ofHom ((LinearMap.ker p).subtype ∘ₗ q), FGModuleCat.ofHom p, w,
    epi_of_surjective _ hp, nonempty_isColimit_of_surjective _ _ w hp ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := hq ⟨y, hy⟩
  exact ⟨x, congrArg Subtype.val hx⟩

end Free

section NatTrans

variable {R : Type v} [Ring R] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
variable (G G' : FGModuleCat.{v} R ⥤ D)

/-- The map `G (Rⁿ) ⟶ G' (Rⁿ)` assembled coordinatewise from a map `φ : G R ⟶ G' R`. -/
abbrev freeApp (φ : G.obj (FGModuleCat.of R R) ⟶ G'.obj (FGModuleCat.of R R)) (n : ℕ) :
    G.obj (freeObj R n) ⟶ G'.obj (freeObj R n) :=
  ∑ i, G.map (freeπ R n i) ≫ φ ≫ G'.map (freeι R n i)

variable {G G'}

/-- If `φ : G R ⟶ G' R` commutes with the endomorphisms of `R`, the maps assembled from it
on free modules of finite rank are natural in morphisms between these. -/
theorem freeApp_naturality [G.Additive] [G'.Additive]
    {φ : G.obj (FGModuleCat.of R R) ⟶ G'.obj (FGModuleCat.of R R)}
    (hφ : ∀ e : FGModuleCat.of R R ⟶ FGModuleCat.of R R, G.map e ≫ φ = φ ≫ G'.map e)
    {m n : ℕ} (g : freeObj R m ⟶ freeObj R n) :
    G.map g ≫ freeApp G G' φ n = freeApp G G' φ m ≫ G'.map g := by
  obtain ⟨e, he⟩ : ∃ e : Fin m → Fin n → (FGModuleCat.of R R ⟶ FGModuleCat.of R R),
      ∀ j i, e j i = freeι R m j ≫ g ≫ freeπ R n i := ⟨_, fun _ _ => rfl⟩
  have h1 : ∀ i, g ≫ freeπ R n i = ∑ j, freeπ R m j ≫ e j i := by
    intro i
    conv_lhs => rw [← Category.id_comp g, ← free_total R m]
    rw [Preadditive.sum_comp, Preadditive.sum_comp]
    simp only [Category.assoc, he]
  have h2 : ∀ j, freeι R m j ≫ g = ∑ i, e j i ≫ freeι R n i := by
    intro j
    conv_lhs => rw [← Category.comp_id g, ← free_total R n]
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
    simp only [Category.assoc, he]
  calc G.map g ≫ freeApp G G' φ n
      = ∑ i, ∑ j, G.map (freeπ R m j) ≫ φ ≫ G'.map (e j i) ≫ G'.map (freeι R n i) := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Category.assoc, ← G.map_comp, h1 i, G.map_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [G.map_comp, Category.assoc, ← Category.assoc (G.map (e j i)), hφ, Category.assoc]
    _ = ∑ j, ∑ i, G.map (freeπ R m j) ≫ φ ≫ G'.map (e j i) ≫ G'.map (freeι R n i) :=
        Finset.sum_comm
    _ = freeApp G G' φ m ≫ G'.map g := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Category.assoc, Category.assoc, ← G'.map_comp, h2 j, G'.map_sum,
          Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [G'.map_comp]

/-- A natural transformation out of an additive functor on finitely generated modules is
given on free modules of finite rank by its component at the ring. -/
theorem app_freeObj [G.Additive] (θ : G ⟶ G') (n : ℕ) :
    θ.app (freeObj R n) = freeApp G G' (θ.app (FGModuleCat.of R R)) n := by
  calc θ.app (freeObj R n) = G.map (𝟙 _) ≫ θ.app (freeObj R n) := by
        rw [G.map_id, Category.id_comp]
    _ = freeApp G G' (θ.app (FGModuleCat.of R R)) n := by
        rw [← free_total R n, G.map_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [G.map_comp, Category.assoc, θ.naturality]

variable [IsNoetherianRing R]

/-- Two natural transformations out of a right exact additive functor on finitely generated
modules over a Noetherian ring agree as soon as their components at the ring agree. -/
theorem natTrans_ext_of_app_ring [G.Additive] [PreservesFiniteColimits G] {θ θ' : G ⟶ G'}
    (h : θ.app (FGModuleCat.of R R) = θ'.app (FGModuleCat.of R R)) : θ = θ' := by
  ext X
  obtain ⟨n, m, r, p, w, hp, -⟩ := exists_presentation R X
  have : Epi (G.map p) := inferInstance
  rw [← cancel_epi (G.map p), θ.naturality, θ'.naturality, app_freeObj, app_freeObj, h]

/-- For a map `φ : G R ⟶ G' R` commuting with the endomorphisms of `R`, each finitely
generated module `X` carries a map `G X ⟶ G' X` compatible with the maps assembled from `φ`
on free modules, along every morphism from a free module of finite rank to `X`. -/
theorem exists_app_of_commute [G.Additive] [G'.Additive] [PreservesFiniteColimits G]
    {φ : G.obj (FGModuleCat.of R R) ⟶ G'.obj (FGModuleCat.of R R)}
    (hφ : ∀ e : FGModuleCat.of R R ⟶ FGModuleCat.of R R, G.map e ≫ φ = φ ≫ G'.map e)
    (X : FGModuleCat.{v} R) :
    ∃ t : G.obj X ⟶ G'.obj X, ∀ (n : ℕ) (g : freeObj R n ⟶ X),
      G.map g ≫ t = freeApp G G' φ n ≫ G'.map g := by
  obtain ⟨n, m, r, p, w, hp, ⟨hc⟩⟩ := exists_presentation R X
  have hcG := isColimitCoforkMapOfIsColimit' G w hc
  have hz : G.map r ≫ freeApp G G' φ n ≫ G'.map p = 0 := by
    rw [← Category.assoc, freeApp_naturality hφ r, Category.assoc, ← G'.map_comp, w,
      G'.map_zero, comp_zero]
  obtain ⟨t, ht⟩ := CokernelCofork.IsColimit.desc' hcG _ hz
  have ht' : G.map p ≫ t = freeApp G G' φ n ≫ G'.map p := ht
  refine ⟨t, fun n' g => ?_⟩
  obtain ⟨l, rfl⟩ := exists_lift_free R g p
  rw [G.map_comp, Category.assoc, ht', ← Category.assoc, freeApp_naturality hφ l,
    Category.assoc, ← G'.map_comp]

/-- Eilenberg–Watts, morphism part: let `G` and `G'` be additive functors on finitely
generated modules over a Noetherian ring `R`, with `G` right exact. Every map
`φ : G R ⟶ G' R` that commutes with the endomorphisms of the module `R` is the component at
`R` of a natural transformation `G ⟶ G'`. -/
theorem exists_natTrans_of_commute [G.Additive] [G'.Additive] [PreservesFiniteColimits G]
    {φ : G.obj (FGModuleCat.of R R) ⟶ G'.obj (FGModuleCat.of R R)}
    (hφ : ∀ e : FGModuleCat.of R R ⟶ FGModuleCat.of R R, G.map e ≫ φ = φ ≫ G'.map e) :
    ∃ θ : G ⟶ G', θ.app (FGModuleCat.of R R) = φ := by
  choose t ht using fun X => exists_app_of_commute hφ X
  refine ⟨{ app := t, naturality := ?_ }, ?_⟩
  · intro X Y f
    obtain ⟨n, m, r, p, w, hp, -⟩ := exists_presentation R X
    have : Epi (G.map p) := inferInstance
    rw [← cancel_epi (G.map p), ← Category.assoc, ← G.map_comp, ht Y n (p ≫ f), G'.map_comp,
      ← Category.assoc, ← ht X n p, Category.assoc]
  · have h := ht (FGModuleCat.of R R) 1 (freeπ R 1 0)
    have hι : G.map (freeι R 1 0) ≫ G.map (freeπ R 1 0) = 𝟙 _ := by
      rw [← G.map_comp, freeι_π_self, G.map_id]
    have hι' : G'.map (freeι R 1 0) ≫ G'.map (freeπ R 1 0) = 𝟙 _ := by
      rw [← G'.map_comp, freeι_π_self, G'.map_id]
    calc t _ = G.map (freeι R 1 0) ≫ G.map (freeπ R 1 0) ≫ t _ := by
          rw [← Category.assoc, hι, Category.id_comp]
      _ = G.map (freeι R 1 0) ≫ freeApp G G' φ 1 ≫ G'.map (freeπ R 1 0) := by rw [h]
      _ = φ := by
          have hone : freeApp G G' φ 1 = G.map (freeπ R 1 0) ≫ φ ≫ G'.map (freeι R 1 0) :=
            Fin.sum_univ_one _
          rw [hone, Category.assoc, Category.assoc, hι', Category.comp_id, ← Category.assoc, hι,
            Category.id_comp]


end NatTrans

section RingObject

variable {R : Type v} [Ring R]

/-- Right multiplication by `r` on the ring, as an endomorphism of the finitely generated
left module `R`. -/
abbrev mulRight (r : R) : FGModuleCat.of R R ⟶ FGModuleCat.of R R :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton R R r)

/-- A morphism out of the module `R` is determined by its value at `1`. -/
theorem hom_ring_ext {X : FGModuleCat.{v} R} {f g : FGModuleCat.of R R ⟶ X}
    (h : f.hom.hom (1 : R) = g.hom.hom (1 : R)) : f = g := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x', rfl⟩ : ∃ x' : R, x' = x := ⟨x, rfl⟩
  have hx : x' = x' • (1 : R) := by rw [smul_eq_mul, mul_one]
  rw [hx]
  exact (map_smul f.hom.hom x' (1 : R)).trans
    ((congrArg (fun t => x' • t) h).trans (map_smul g.hom.hom x' (1 : R)).symm)

/-- Every endomorphism of the left module `R` is right multiplication by its value at `1`. -/
theorem eq_mulRight (e : FGModuleCat.of R R ⟶ FGModuleCat.of R R) :
    e = mulRight (e.hom.hom (1 : R)) :=
  hom_ring_ext (one_smul R _).symm

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] {G G' : FGModuleCat.{v} R ⥤ D}
variable [IsNoetherianRing R]

/-- Two natural transformations out of a right exact additive functor on finitely generated
modules agree as soon as their components at one module isomorphic to the ring agree. -/
theorem natTrans_ext_of_app_iso [G.Additive] [PreservesFiniteColimits G] {Q : FGModuleCat.{v} R}
    (i : Q ≅ FGModuleCat.of R R) {θ θ' : G ⟶ G'} (h : θ.app Q = θ'.app Q) : θ = θ' := by
  apply natTrans_ext_of_app_ring
  have key : ∀ t : G ⟶ G', t.app (FGModuleCat.of R R) = G.map i.inv ≫ t.app Q ≫ G'.map i.hom := by
    intro t
    rw [← t.naturality, ← Category.assoc, ← G.map_comp, i.inv_hom_id, G.map_id,
      Category.id_comp]
  rw [key θ, key θ', h]

/-- A map `G Q ⟶ G' Q`, for a module `Q` isomorphic to the ring, that commutes with the
endomorphisms of `Q` is the component at `Q` of a natural transformation `G ⟶ G'`, when `G`
and `G'` are additive and `G` is right exact. -/
theorem exists_natTrans_of_commute_iso [G.Additive] [G'.Additive] [PreservesFiniteColimits G]
    {Q : FGModuleCat.{v} R} (i : Q ≅ FGModuleCat.of R R) {φ : G.obj Q ⟶ G'.obj Q}
    (hφ : ∀ e : Q ⟶ Q, G.map e ≫ φ = φ ≫ G'.map e) : ∃ θ : G ⟶ G', θ.app Q = φ := by
  obtain ⟨θ, hθ⟩ := exists_natTrans_of_commute (G := G) (G' := G')
    (φ := G.map i.inv ≫ φ ≫ G'.map i.hom) (fun e => by
      have h := hφ (i.hom ≫ e ≫ i.inv)
      calc G.map e ≫ G.map i.inv ≫ φ ≫ G'.map i.hom
          = G.map i.inv ≫ (G.map (i.hom ≫ e ≫ i.inv) ≫ φ) ≫ G'.map i.hom := by
            simp only [← Category.assoc, ← G.map_comp]
            simp
        _ = (G.map i.inv ≫ φ ≫ G'.map i.hom) ≫ G'.map e := by
            rw [h]
            simp only [Category.assoc, ← G'.map_comp]
            simp)
  refine ⟨θ, ?_⟩
  have hn := θ.naturality i.hom
  calc θ.app Q = θ.app Q ≫ G'.map i.hom ≫ G'.map i.inv := by
        rw [← G'.map_comp, i.hom_inv_id, G'.map_id, Category.comp_id]
    _ = G.map i.hom ≫ (G.map i.inv ≫ φ ≫ G'.map i.hom) ≫ G'.map i.inv := by
        rw [← Category.assoc, ← hn, hθ, Category.assoc]
    _ = φ := by
        simp only [Category.assoc, ← G'.map_comp, i.hom_inv_id, G'.map_id, Category.comp_id]
        rw [← Category.assoc, ← G.map_comp, i.hom_inv_id, G.map_id, Category.id_comp]

end RingObject

section Exact

variable {R : Type u} [Ring R]

/-- A cokernel in the category of finitely generated modules is surjective. -/
theorem surjective_of_isColimit {X Y Z : FGModuleCat.{v} R} {r : X ⟶ Y} {p : Y ⟶ Z}
    {w : r ≫ p = 0} (hc : IsColimit (CokernelCofork.ofπ p w)) :
    Function.Surjective p.hom.hom := by
  have : Epi p := Cofork.IsColimit.epi hc
  exact surjective_of_epi p

/-- A morphism of finitely generated modules and a cokernel of it form an exact pair of
linear maps. -/
theorem exact_of_isColimit {X Y Z : FGModuleCat.{v} R} {r : X ⟶ Y} {p : Y ⟶ Z}
    {w : r ≫ p = 0} (hc : IsColimit (CokernelCofork.ofπ p w)) :
    Function.Exact r.hom.hom p.hom.hom := by
  intro y
  constructor
  · intro hy
    let q : Y ⟶ FGModuleCat.of R (Y ⧸ LinearMap.range r.hom.hom) :=
      FGModuleCat.ofHom (LinearMap.range r.hom.hom).mkQ
    have hq : r ≫ q = 0 := by
      refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ x)
    obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc' hc q hq
    have hd' : p ≫ d = q := hd
    have h0 : q.hom.hom y = 0 := by
      rw [← hd']
      change d.hom.hom (p.hom.hom y) = 0
      rw [hy, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).1 h0
  · rintro ⟨x, rfl⟩
    rw [hom_eq_zero_iff] at w
    exact LinearMap.congr_fun w x

variable {R' : Type u'} [Ring R'] [IsNoetherianRing R] [IsNoetherianRing R']

/-- An additive functor between categories of finitely generated modules over Noetherian
rings preserves finite colimits as soon as it takes every exact pair of linear maps with
surjective second map to such a pair. -/
theorem preservesFiniteColimits_of_exact (F : FGModuleCat.{v} R ⥤ FGModuleCat.{v'} R')
    [F.Additive]
    (h : ∀ {X Y Z : FGModuleCat.{v} R} (r : X ⟶ Y) (p : Y ⟶ Z),
      Function.Exact r.hom.hom p.hom.hom → Function.Surjective p.hom.hom →
        Function.Exact (F.map r).hom.hom (F.map p).hom.hom ∧
          Function.Surjective (F.map p).hom.hom) :
    PreservesFiniteColimits F := by
  have hpres : ∀ {X Y : FGModuleCat.{v} R} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F := by
    intro X Y f
    refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f) ?_
    apply (CokernelCofork.isColimitMapCoconeEquiv _ F).2
    have hc : IsColimit (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)) :=
      cokernelIsCokernel f
    obtain ⟨hex, hs⟩ := h f (cokernel.π f) (exact_of_isColimit hc) (surjective_of_isColimit hc)
    have w : F.map f ≫ F.map (cokernel.π f) = 0 := by
      rw [← F.map_comp, cokernel.condition, F.map_zero]
    exact (nonempty_isColimit_of_surjective _ _ w hs (LinearMap.exact_iff.1 hex).le).some
  exact Functor.preservesFiniteColimits_of_preservesCokernels F

end Exact

end TensorCat.FiniteModules
