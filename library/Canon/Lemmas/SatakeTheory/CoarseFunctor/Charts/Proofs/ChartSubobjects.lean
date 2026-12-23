import Canon.Lemmas.Algebra.Homology.DerivedCategory.SubmodulePresentation
import Canon.Lemmas.CategoryTheory.Triangulated.TStructureImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.DirectImage

/-!
# Subobjects of crystals from one chart

Let `F` be a crystal in the heart and `b` a smooth point of a prestack, with smooth maps `m`, `n` to
the coproduct of two copies of `b`. A submodule of the module of `F` on the chart of `b` comes from
a subobject of `F` if its two inverse images along `m` and `n` agree. This holds for the kernel of a
map `f` to a module supported on a closed subset `Z` of the chart, if the two inverse images of `f`
agree along maps of points that meet all components of the inverse image of `Z`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_quotient_of_comp_eq_zero`,
  `SatakeTheory.CoarseFunctor.Joint.exists_quotient`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite Limits Simplicial
open Pretriangulated Triangulated
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] SmoothCrystals.functionsModule

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- Restriction to the chart of `b` has a right adjoint, and maps from crystals on the chart to its
values are determined by their pullbacks to the chart of the coproduct of two copies of `b`. -/
theorem exists_pushforward_pair {b c : X.obj}
    (hb : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : b ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {m n : b ⟶ c} (hc : ∀ {y : X.obj} (f g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (W : ChartCrystal b) :
    ∃ (G : StableHomotopy (isStableCategory_qcoh X.deRham)) (ε : (toChart b).obj G ⟶ W),
      (∀ N, Function.Bijective fun φ : N ⟶ G => (toChart b).map φ ≫ ε) ∧
      ∀ N : ChartCrystal b, Function.Injective fun φ : N ⟶ (toChart b).obj G =>
        (chartPull n).map φ ≫ eqToHom (Functor.congr_obj (toChart_chartPull_eq m n) G) ≫
          (chartPull m).map ε :=
  exists_pushforward hb (fun f g => by simpa only [and_comm] using hc g f) W

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The module over the operators of a crystal on the chart of a point. -/
abbrev chartValues (b : X.obj) [Algebra.Smooth k (X.p.obj b)] :
    ChartCrystal b ⥤ ModuleCat.{u} (differentialOperators k (X.p.obj b)) :=
  chartOperators b ⋙ DerivedCategory.homologyFunctor _ 0

section Subobject

variable {b c : X.obj} [Algebra.Smooth k (X.p.obj b)] [Algebra.Smooth k (X.p.obj c)]
  (hl : X.HasInfinitesimalLifting b)
  (hb : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : b ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  {m n : b ⟶ c} (hc : ∀ {y : X.obj} (f g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  (hm : (X.p.map m).hom.toRingHom.Smooth) (hn : (X.p.map n).hom.toRingHom.Smooth)
  (t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)))
  (ht : ∀ n F, (t.le n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)],
      X.HasInfinitesimalLifting w → ∀ m > n, IsZero ((chartCohomology w m).obj F)) ∧
    (t.ge n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)],
      X.HasInfinitesimalLifting w → ∀ m < n, IsZero ((chartCohomology w m).obj F)))
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)} [t.IsLE F 0] [t.IsGE F 0]
  {J : Type*} {d : J → X.obj} [∀ l, Algebra.Smooth k (X.p.obj (d l))] (e : ∀ l, c ⟶ d l)
  (he : ∀ l, (X.p.map (m ≫ e l)).hom.toRingHom.Flat) {I : Ideal (X.p.obj b)}
  (hI : (I.map (X.p.map m).hom).IsRadical)
  (hE : ∀ q ∈ (I.map (X.p.map m).hom).minimalPrimes, ∃ l, q.map (X.p.map (e l)).hom ≠ ⊤)
  {M : ModuleCat.{u} (differentialOperators k (X.p.obj b))}
  (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0) {ι : Type*}
  (ψ : Submodule.torsionBySet (X.p.obj b) M I →ₗ[X.p.obj b] ι →₀ X.p.obj b ⧸ I)
  (hψ : Function.Injective ψ) {W : ChartCrystal b}
  (j : (chartOperators b).obj W ≅ (DerivedCategory.singleFunctor _ 0).obj M)
  (f : (toChart b).obj F ⟶ W)
  (hf : ∀ l, ∃ θ : (chartPull (n ≫ e l)).obj W ⟶ (chartPull (m ≫ e l)).obj W,
    (chartPull (n ≫ e l)).map f ≫ θ =
      eqToHom (Functor.congr_obj (toChart_chartPull_eq (m ≫ e l) (n ≫ e l)) F) ≫
        (chartPull (m ≫ e l)).map f)

include hm hn he hI hE hM hψ j hf in
/-- A map `κ` to `F` with `κ ≫ f = 0` has inverse image along `n` zero in that of `W` along `m`. -/
theorem map_comp_eq_zero {D : ChartCrystal b}
    {P : ModuleCat.{u} (differentialOperators k (X.p.obj b))} [Projective P]
    (i : (chartOperators b).obj D ≅ (DerivedCategory.singleFunctor _ 0).obj P)
    {κ : D ⟶ (toChart b).obj F} (h : κ ≫ f = 0) :
    (chartPull n).map κ ≫ eqToHom (Functor.congr_obj (toChart_chartPull_eq m n) F) ≫
      (chartPull m).map f = 0 :=
  eq_zero_of_map_chartPull hm hn e he hI hE hM ψ hψ i j _ fun l => by
    obtain ⟨θ, hθ⟩ := hf l
    exact Functor.map_comp_eqToHom_comp_eq_zero (toChart_chartPull_eq m n)
      (chartPull_chartPull n (e l)) (chartPull_chartPull m (e l))
      (toChart_chartPull_eq (m ≫ e l) (n ≫ e l)) h hθ

include hl ht in
omit [Algebra.Smooth k (X.p.obj c)] in
/-- The complex of a crystal in the heart, on a chart. -/
theorem isGE_isLE_chartOperators :
    ((chartOperators b).obj ((toChart b).obj F)).IsGE 0 ∧
      ((chartOperators b).obj ((toChart b).obj F)).IsLE 0 := by
  obtain ⟨i⟩ := nonempty_chartOperators_iso b
  have hL : ((chartComplex b).obj F).IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i hi =>
    ((ht 0 F).1.1 (t.le_of_isLE F 0)) b hl i hi
  have hL' : ((chartComplex b).obj F).IsGE 0 := (DerivedCategory.isGE_iff _ _).2 fun i hi =>
    ((ht 0 F).2.1 (t.ge_of_isGE F 0)) b hl i hi
  exact ⟨DerivedCategory.TStructure.t.isGE_of_iso (i.symm.app F) 0,
    DerivedCategory.TStructure.t.isLE_of_iso (i.symm.app F) 0⟩

include hl ht j in
omit [Algebra.Smooth k (X.p.obj c)] in
/-- The kernel of `f` on modules is the image of a projective module. -/
theorem exists_chartKernel :
    ∃ (P : ModuleCat.{u} (differentialOperators k (X.p.obj b))) (_ : Projective P)
      (D : ChartCrystal b)
      (_ : (chartOperators b).obj D ≅ (DerivedCategory.singleFunctor _ 0).obj P)
      (κ : D ⟶ (toChart b).obj F), κ ≫ f = 0 ∧ ∀ x, ((chartValues b).map f).hom x = 0 →
        ∃ y, ((chartValues b).map κ).hom y = x := by
  obtain ⟨_, _⟩ := isGE_isLE_chartOperators hl t ht (F := F)
  obtain ⟨P, hP, κ, hκ, h₁⟩ :=
    DerivedCategory.exists_presentation ((chartOperators b).map f ≫ j.hom)
  exact ⟨P, hP, Functor.exists_lift _ _ hκ h₁⟩

include hl hb hc ht j in
omit [Algebra.Smooth k (X.p.obj c)] in
/-- **The kernel of a map `f` of modules on one chart comes from a subobject** if it is the image of
a map whose pullback along `n` is zero after that of `f` along `m`. -/
theorem exists_quotient_of_comp_eq_zero {D : ChartCrystal b} {κ : D ⟶ (toChart b).obj F}
    (hκ : ∀ x, ((chartValues b).map f).hom x = 0 → ∃ y, ((chartValues b).map κ).hom y = x)
    (h : (chartPull n).map κ ≫ eqToHom (Functor.congr_obj (toChart_chartPull_eq m n) F) ≫
      (chartPull m).map f = 0) :
    ∃ (K J : StableHomotopy (isStableCategory_qcoh X.deRham)) (i : K ⟶ F) (q : F ⟶ J)
      (δ : J ⟶ K⟦(1 : ℤ)⟧), Triangle.mk i q δ ∈ distTriang _ ∧ t.IsLE K 0 ∧ t.IsGE K 0 ∧
        t.IsLE J 0 ∧ t.IsGE J 0 ∧ ∀ x, ((chartValues b).map ((toChart b).map q)).hom x = 0 ↔
          ((chartValues b).map f).hom x = 0 := by
  obtain ⟨G, ε, h₃, h₄⟩ := exists_pushforward_pair hb hc W
  obtain ⟨φ, hφ⟩ := (h₃ F).2 f
  have h₆ : κ ≫ (toChart b).map φ = 0 := h₄ _ (by
    refine (Functor.map_comp_eqToHom_comp (toChart_chartPull_eq m n) κ φ ε).trans ?_
    rw [← hφ] at h
    refine h.trans (Eq.symm ?_)
    change (chartPull n).map 0 ≫ _ = 0
    rw [Functor.map_zero, zero_comp])
  have hG : t.IsGE G 0 := (t.isGE_iff_orthogonal (-1) 0 rfl G).2 fun N g hN => (h₃ N).1 <| by
    have hN' : ((chartComplex b).obj N).IsLE (-1) := (DerivedCategory.isLE_iff _ _).2 fun i hi =>
      ((ht (-1) N).1.1 (t.le_of_isLE N (-1))) b hl i hi
    obtain ⟨l⟩ := nonempty_chartOperators_iso b
    have h₀ : ∀ u : (toChart b).obj N ⟶ W, u = 0 :=
      Functor.eq_zero_of_forall_eq_zero (chartOperators b) (l.app N) j fun v =>
        DerivedCategory.TStructure.t.zero v (-1) 0 neg_one_lt_zero
    exact (h₀ _).trans (h₀ _).symm
  obtain ⟨K, J, L, i, q, δ, l, v, δ', hT, hT', hqv, hK, hK', hJ, hJ', hLL⟩ := t.exists_image φ
  refine ⟨K, J, i, q, δ, hT, hK, hK', hJ, hJ', fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact Functor.map_apply_eq_zero (chartValues b) hφ
      (Functor.map_apply_eq_zero (toChart b ⋙ chartValues b) hqv hx)
  · have : (chartCohomology b 0).IsHomological := isHomological_chartModule b
    have h₁ : Mono ((chartCohomology b 0).map v) :=
      ((chartCohomology b 0).map_distinguished_exact _ hT').mono_g
        (((ht 1 L).2.1 (t.ge_of_isGE L 1) b hl 0 one_pos).eq_of_src _ _)
    obtain ⟨i⟩ := nonempty_chartOperators_iso b
    let i' := Functor.isoWhiskerRight i (DerivedCategory.homologyFunctor _ 0)
    have h₂ : Mono ((toChart b ⋙ chartValues b).map v) :=
      ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
        (Arrow.isoMk (i'.app J) (i'.app G) (i'.hom.naturality v).symm)).2 h₁
    refine (ModuleCat.mono_iff_injective _).1 h₂ (Eq.trans ?_ (map_zero _).symm)
    obtain ⟨y, rfl⟩ := hκ x hx
    have hy := Functor.map_map_apply_eq_zero (chartValues b) h₆ y
    rw [← hqv] at hy
    exact (ConcreteCategory.congr_hom ((toChart b ⋙ chartValues b).map_comp q v) _).symm.trans hy

include hl hb hc hm hn ht he hI hE hM hψ j hf in
/-- **The kernel of a map of modules on one chart comes from a subobject.** -/
theorem exists_quotient :
    ∃ (K J : StableHomotopy (isStableCategory_qcoh X.deRham)) (i : K ⟶ F) (q : F ⟶ J)
      (δ : J ⟶ K⟦(1 : ℤ)⟧), Triangle.mk i q δ ∈ distTriang _ ∧ t.IsLE K 0 ∧ t.IsGE K 0 ∧
        t.IsLE J 0 ∧ t.IsGE J 0 ∧ ∀ x, ((chartValues b).map ((toChart b).map q)).hom x = 0 ↔
          ((chartValues b).map f).hom x = 0 := by
  obtain ⟨P, hP, D, i, κ, hκ, h₁⟩ := exists_chartKernel hl t ht j f
  exact exists_quotient_of_comp_eq_zero hl hb hc t ht j f h₁
    (map_comp_eq_zero hm hn e he hI hE hM ψ hψ j f hf i hκ)

end Subobject

end SatakeTheory.CoarseFunctor.Joint
