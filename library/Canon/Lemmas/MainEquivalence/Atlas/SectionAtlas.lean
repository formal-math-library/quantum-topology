import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalCospan
import Canon.Lemmas.MainEquivalence.Atlas.LineCoordinates
import Canon.Lemmas.MainEquivalence.DeepBundles.Factorisation
import Canon.MainEquivalence.DoubleCosetAtlas

/-!
# Natural families that are atlases of a double coset groupoid

Let `s : 𝔸ᵀ → N` be a natural family of points of a unipotent group over the overlap of two
charts. If the coordinates of `s` depend on the parameters in a triangular way, and the linear parts
span the first cohomology of the lines, then the universal member of the family is an atlas of the
double cosets for the two charts.

## Main results

* `PositiveGradedBialgebra.Generators.exists_isAtlas`
-/

noncomputable section

universe u v w

open CategoryTheory TensorProduct BunUnipotent

/-- Free generators of an algebra. -/
theorem CommAlgCat.existsUnique_of_bijective_aeval {k : Type u} [CommRing k] {T : Type*}
    {A B : CommAlgCat.{u} k} {v₀ : T → A} (h : Function.Bijective (MvPolynomial.aeval (R := k) v₀))
    (v : T → B) : ∃! e : A ⟶ B, ∀ t, e (v₀ t) = v t := by
  let E := AlgEquiv.ofBijective (MvPolynomial.aeval v₀) h
  refine ⟨CommAlgCat.ofHom ((MvPolynomial.aeval v).comp E.symm.toAlgHom), fun t ↦ ?_, fun e he ↦ ?_⟩
  · have : E.symm (v₀ t) = .X t := E.symm_apply_eq.2 (MvPolynomial.aeval_X v₀ t).symm
    simp [this]
  · have h' : e.hom.comp (MvPolynomial.aeval v₀) = MvPolynomial.aeval v :=
      MvPolynomial.algHom_ext fun t ↦ by simpa using he t
    refine CommAlgCat.hom_ext (AlgHom.ext fun y ↦ ?_)
    obtain ⟨q, rfl⟩ := E.surjective y
    exact (AlgHom.congr_fun h' q).trans (congrArg _ (E.symm_apply_apply q).symm)

namespace PositiveGradedBialgebra.Generators

open HopfAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
  {I : Type v} [DecidableEq I] (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜)
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  {τ : chartFunctor R ⋙ pointsFunctor k H ⟶ chartFunctor R ⋙ pointsFunctor k H} {t : I → R}
  {ι : Type} [Fintype ι] {β : ι → I} {f : ι → R}

/-- The unknowns over a generator: its coordinates on the two charts and the parameters that belong
to it. -/
abbrev Unknowns (R₀ R₁ : CommAlgCat.{u} k) (β : ι → I) (C : CommAlgCat.{u} k) (i : I) : Type u :=
  (R₀ ⊗[k] C × R₁ ⊗[k] C) × ({x // β x = i} → C)

omit [CharZero k] in
/-- The twist on points. -/
abbrev twistPoint (τ : chartFunctor R ⋙ pointsFunctor k H ⟶ chartFunctor R ⋙ pointsFunctor k H)
    (C : CommAlgCat.{u} k) (g : Points k H (R ⊗[k] C)) : Points k H (R ⊗[k] C) :=
  τ.app C g

/-- The error of an arrow from `s v` to `g`. -/
def arrowError (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R)
    (τ : chartFunctor R ⋙ pointsFunctor k H ⟶ chartFunctor R ⋙ pointsFunctor k H)
    (s : ∀ C : CommAlgCat.{u} k, (ι → C) → Points k H (R ⊗[k] C)) {C : CommAlgCat.{u} k}
    (g : Points k H (R ⊗[k] C)) (z : ∀ i, Unknowns R₀ R₁ β C i) : Points k H (R ⊗[k] C) :=
  pointsMap k H ((chartMap a₀).app C).hom ((G.pointsEquiv hA).symm fun i ↦ (z i).1.1) *
    s C (fun x ↦ (z (β x)).2 ⟨x, rfl⟩) *
    (g * twistPoint τ C (pointsMap k H ((chartMap a₁).app C).hom
      ((G.pointsEquiv hA).symm fun i ↦ (z i).1.2)))⁻¹

/-- The error changes by the sum over one line if the unknowns of lower level stay the same. -/
theorem coord_arrowError_sub
    (hτ : ∀ (C : CommAlgCat.{u} k) (g : Points k H (R ⊗[k] C)) (i : I),
      G.coord (twistPoint τ C g) i = (t i ⊗ₜ 1) * G.coord g i)
    {s : ∀ C : CommAlgCat.{u} k, (ι → C) → Points k H (R ⊗[k] C)}
    (hsc : ∀ (C : CommAlgCat.{u} k) (v v' : ι → C) (i : I),
      (∀ x, deg (G.degree (β x)) < deg (G.degree i) → v x = v' x) →
        G.coord (s C v) i - G.coord (s C v') i = ∑ x : {x // β x = i}, f x ⊗ₜ (v x - v' x))
    {C : CommAlgCat.{u} k} (g : Points k H (R ⊗[k] C)) {z z' : ∀ i, Unknowns R₀ R₁ β C i} {i : I}
    (h : ∀ j, deg (G.degree j) < deg (G.degree i) → z j = z' j) :
    G.coord (G.arrowError hA a₀ a₁ τ s g z) i - G.coord (G.arrowError hA a₀ a₁ τ s g z') i =
      lineSumOver a₀ a₁ (t i) (fun x : {x // β x = i} ↦ f x) C (z i) -
        lineSumOver a₀ a₁ (t i) (fun x : {x // β x = i} ↦ f x) C (z' i) := by
  have hv (x) (hx : deg (G.degree (β x)) < deg (G.degree i)) :
      (z (β x)).2 ⟨x, rfl⟩ = (z' (β x)).2 ⟨x, rfl⟩ := by rw [h _ hx]
  have hl (z : ∀ i, Unknowns R₀ R₁ β C i) (j) : G.coord (pointsMap k H ((chartMap a₀).app C).hom
      ((G.pointsEquiv hA).symm fun i ↦ (z i).1.1)) j = (chartMap a₀).app C (z j).1.1 := by
    rw [G.coord_pointsMap, G.coord_pointsEquiv_symm]
  have hr (z : ∀ i, Unknowns R₀ R₁ β C i) (j) : G.coord (twistPoint τ C (pointsMap k H
      ((chartMap a₁).app C).hom ((G.pointsEquiv hA).symm fun i ↦ (z i).1.2))) j =
        (t j ⊗ₜ 1) * (chartMap a₁).app C (z j).1.2 := by
    rw [hτ, G.coord_pointsMap, G.coord_pointsEquiv_symm]
  have el : G.Agree (deg := deg) (deg (G.degree i)) (pointsMap k H ((chartMap a₀).app C).hom
      ((G.pointsEquiv hA).symm fun i ↦ (z i).1.1)) (pointsMap k H ((chartMap a₀).app C).hom
      ((G.pointsEquiv hA).symm fun i ↦ (z' i).1.1)) := fun j hj ↦ by rw [hl, hl, h j hj]
  have er : G.Agree (deg := deg) (deg (G.degree i)) (twistPoint τ C (pointsMap k H
      ((chartMap a₁).app C).hom ((G.pointsEquiv hA).symm fun i ↦ (z i).1.2)))
      (twistPoint τ C (pointsMap k H ((chartMap a₁).app C).hom
        ((G.pointsEquiv hA).symm fun i ↦ (z' i).1.2))) := fun j hj ↦ by rw [hr, hr, h j hj]
  have es : G.Agree (deg := deg) (deg (G.degree i)) (s C fun x ↦ (z (β x)).2 ⟨x, rfl⟩)
      (s C fun x ↦ (z' (β x)).2 ⟨x, rfl⟩) := fun j hj ↦ by
    rw [← sub_eq_zero, hsc C _ _ j fun x hx ↦ hv x (hx.trans hj)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hv x (by rw [x.2]; exact hj), sub_self, tmul_zero]
  have e1 : G.Agree (deg := deg) (deg (G.degree i)) g g := fun _ _ ↦ rfl
  refine (G.coord_mul_sub hA (G.agree_mul hA el es)
    (G.agree_inv hA (G.agree_mul hA e1 er))).trans ?_
  rw [G.coord_mul_sub hA el es, G.coord_inv_sub hA (G.agree_mul hA e1 er),
    G.coord_mul_sub hA e1 er, hl, hl, hr, hr, hsc C _ _ i hv]
  simp only [lineSumOver, tmul_sub, Finset.sum_sub_distrib]
  have hsum (z : ∀ i, Unknowns R₀ R₁ β C i) : ∑ x : {x // β x = i}, f x ⊗ₜ[k] (z (β x)).2 ⟨x, rfl⟩ =
      ∑ x : {x // β x = i}, f x ⊗ₜ[k] (z i).2 x :=
    Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ by subst hx; rfl
  rw [hsum, hsum]
  ring

/-- The unknowns after a change of algebra. -/
def mapUnknowns {B C : CommAlgCat.{u} k} (h : B ⟶ C) (z : ∀ i, Unknowns R₀ R₁ β B i) (i : I) :
    Unknowns R₀ R₁ β C i :=
  (((chartFunctor R₀).map h (z i).1.1, (chartFunctor R₁).map h (z i).1.2), fun x ↦ h ((z i).2 x))

omit [DecidableEq I] [Fintype ι] in
/-- The error is natural. -/
theorem pointsMap_arrowError
    {s : ∀ C : CommAlgCat.{u} k, (ι → C) → Points k H (R ⊗[k] C)}
    (hs : ∀ {A B : CommAlgCat.{u} k} (h : A ⟶ B) (v : ι → A),
      pointsMap k H ((chartFunctor R).map h).hom (s A v) = s B (fun x ↦ h (v x)))
    {B C : CommAlgCat.{u} k} (h : B ⟶ C) (g : Points k H (R ⊗[k] B))
    (z : ∀ i, Unknowns R₀ R₁ β B i) :
    pointsMap k H ((chartFunctor R).map h).hom (G.arrowError hA a₀ a₁ τ s g z) =
      G.arrowError hA a₀ a₁ τ s (pointsMap k H ((chartFunctor R).map h).hom g)
        (mapUnknowns h z) := by
  have e (R' : CommAlgCat.{u} k) (c : I → R' ⊗[k] B) :
      pointsMap k H ((chartFunctor R').map h).hom ((G.pointsEquiv hA).symm c) =
        (G.pointsEquiv hA).symm fun i ↦ (chartFunctor R').map h (c i) := by
    refine G.ext_coord hA fun i ↦ ?_
    rw [G.coord_pointsMap, G.coord_pointsEquiv_symm, G.coord_pointsEquiv_symm]
  have e₀ : pointsMap k H ((chartFunctor R).map h).hom (pointsMap k H ((chartMap a₀).app B).hom
      ((G.pointsEquiv hA).symm fun i ↦ (z i).1.1)) = pointsMap k H ((chartMap a₀).app C).hom
        (pointsMap k H ((chartFunctor R₀).map h).hom ((G.pointsEquiv hA).symm fun i ↦ (z i).1.1)) :=
    (ConcreteCategory.congr_hom ((Functor.whiskerRight (chartMap a₀) (pointsFunctor k H)).naturality
      h) _).symm
  have e₁ : pointsMap k H ((chartFunctor R).map h).hom (twistPoint τ B (pointsMap k H
      ((chartMap a₁).app B).hom ((G.pointsEquiv hA).symm fun i ↦ (z i).1.2))) =
        twistPoint τ C (pointsMap k H ((chartMap a₁).app C).hom
        (pointsMap k H ((chartFunctor R₁).map h).hom
          ((G.pointsEquiv hA).symm fun i ↦ (z i).1.2))) :=
    (ConcreteCategory.congr_hom ((Functor.whiskerRight (chartMap a₁) (pointsFunctor k H) ≫
      τ).naturality h) _).symm
  simp only [arrowError, map_mul, map_inv, hs, e₀, e₁, e]
  rfl

/-- The unknowns over all generators are determined by the error and coordinates. -/
theorem bijective_arrowError [Finite I]
    (hτ : ∀ (C : CommAlgCat.{u} k) (g : Points k H (R ⊗[k] C)) (i : I),
      G.coord (twistPoint τ C g) i = (t i ⊗ₜ 1) * G.coord g i)
    {s : ∀ C : CommAlgCat.{u} k, (ι → C) → Points k H (R ⊗[k] C)}
    (hsc : ∀ (C : CommAlgCat.{u} k) (v v' : ι → C) (i : I),
      (∀ x, deg (G.degree (β x)) < deg (G.degree i) → v x = v' x) →
        G.coord (s C v) i - G.coord (s C v') i = ∑ x : {x // β x = i}, f x ⊗ₜ (v x - v' x))
    {C : CommAlgCat.{u} k} (g : Points k H (R ⊗[k] C)) {n : I → ℕ}
    {κ : ∀ i, Unknowns R₀ R₁ β C i → Fin (n i) → C}
    (hκ : ∀ i, Function.Bijective fun x ↦
      (lineSumOver a₀ a₁ (t i) (fun x : {x // β x = i} ↦ f x) C x, κ i x)) :
    Function.Bijective fun (z : ∀ i, Unknowns R₀ R₁ β C i) i ↦
      (G.coord (G.arrowError hA a₀ a₁ τ s g z) i, κ i (z i)) := by
  refine bijective_of_triangular (fun i ↦ (deg (G.degree i)).toNat) _ (fun i x y hxy hi ↦ ?_)
    fun i x ↦ ?_
  · refine Prod.ext ?_ (congrArg (κ i) hi)
    have h := G.coord_arrowError_sub (a₀ := a₀) (a₁ := a₁) hA hτ hsc g (z := x) (z' := y) (i := i)
      fun j hj ↦ hxy j (by have := G.zero_lt_deg_degree hA j; omega)
    rwa [hi, sub_self, sub_eq_zero] at h
  · have h (a : Unknowns R₀ R₁ β C i) := G.coord_arrowError_sub (a₀ := a₀) (a₁ := a₁) hA hτ hsc g
      (z := Function.update x i a) (z' := x) (i := i) fun j hj ↦ by
        rw [Function.update_of_ne (by rintro rfl; exact hj.false)]
    simp only [Function.update_self, sub_eq_iff_eq_add, sub_add_eq_add_sub, add_sub_assoc] at h ⊢
    simp only [h]
    exact ((Equiv.addRight _).prodCongr (Equiv.refl _)).bijective.comp (hκ i)

include hA in
/-- **Families that are linear in each layer are atlases.** -/
theorem exists_isAtlas [Finite I]
    (hτ : ∀ (C : CommAlgCat.{u} k) (g : Points k H (R ⊗[k] C)) (i : I),
      G.coord (twistPoint τ C g) i = (t i ⊗ₜ 1) * G.coord g i)
    {s : ∀ C : CommAlgCat.{u} k, (ι → C) → Points k H (R ⊗[k] C)}
    (hs : ∀ {A B : CommAlgCat.{u} k} (h : A ⟶ B) (v : ι → A),
      pointsMap k H ((chartFunctor R).map h).hom (s A v) = s B (fun x ↦ h (v x)))
    (hsc : ∀ (C : CommAlgCat.{u} k) (v v' : ι → C) (i : I),
      (∀ x, deg (G.degree (β x)) < deg (G.degree i) → v x = v' x) →
        G.coord (s C v) i - G.coord (s C v') i = ∑ x : {x // β x = i}, f x ⊗ₜ (v x - v' x))
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ (t i)))]
    (hf : ∀ i, Submodule.span k (Set.range fun x : {x // β x = i} ↦ f x) ⊔
      LinearMap.range (lineDifference a₀ a₁ (t i)) = ⊤) :
    ∃ N, ∀ {A₀ : CommAlgCat.{u} k} {v₀ : ι → A₀},
      Function.Bijective (MvPolynomial.aeval (R := k) v₀) →
        (chartCospan (pointsFunctor k H) a₀ a₁ τ).IsAtlasObject (s A₀ v₀) N := by
  have := Fintype.ofFinite I
  choose n κ hκ hbij using fun i ↦ exists_lineCoordinates a₀ a₁ (t i)
    (fun x : {x // β x = i} ↦ f x) (hf i)
  let e : (Σ i, Fin (n i)) ≃ Fin (Fintype.card (Σ i, Fin (n i))) := Fintype.equivFin _
  have hF (C : CommAlgCat.{u} k) (g : Points k H (R ⊗[k] C)) := G.bijective_arrowError hA hτ hsc g
    fun i ↦ hbij i C
  have hcar (C : CommAlgCat.{u} k) (g : Points k H (R ⊗[k] C)) (z : ∀ i, Unknowns R₀ R₁ β C i) :
      (chartCospan (pointsFunctor k H) a₀ a₁ τ).Carries (s C fun x ↦ (z (β x)).2 ⟨x, rfl⟩) g
        ((G.pointsEquiv hA).symm fun i ↦ (z i).1.1, (G.pointsEquiv hA).symm fun i ↦ (z i).1.2) ↔
      ∀ i, G.coord (G.arrowError hA a₀ a₁ τ s g z) i = 0 := by
    refine (mul_inv_eq_one (G := Points k H (R ⊗[k] C))).symm.trans ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · exact (congrArg (fun g ↦ G.coord g i) h).trans (G.coord_one hA i)
    · exact G.ext_coord hA fun i ↦ (h i).trans (G.coord_one hA i).symm
  refine ⟨Fintype.card (Σ i, Fin (n i)), fun {A₀ v₀} hv₀ A g ↦ ?_⟩
  have hv₀ {B : CommAlgCat.{u} k} := CommAlgCat.existsUnique_of_bijective_aeval (B := B) hv₀
  obtain ⟨B, j, x, hfree, -⟩ := exists_isFreeExtension A (Fintype.card (Σ i, Fin (n i)))
  obtain ⟨z, hz⟩ := (hF B (pointsMap k H ((chartFunctor R).map j).hom g)).2
    fun i ↦ (0, fun a ↦ x (e ⟨i, a⟩))
  have hz₀ (i) := congrArg Prod.fst (congrFun hz i)
  have hz₁ (i) := congrArg Prod.snd (congrFun hz i)
  obtain ⟨i₀, hi₀, -⟩ := hv₀ fun x ↦ (z (β x)).2 ⟨x, rfl⟩
  have hs' {C : CommAlgCat.{u} k} (v : A₀ ⟶ C) :
      (chartCospan (pointsFunctor k H) a₀ a₁ τ).M.map v (s A₀ v₀) = s C fun x ↦ v (v₀ x) := hs v v₀
  refine ⟨B, j, x, i₀, ((G.pointsEquiv hA).symm fun i ↦ (z i).1.1,
    (G.pointsEquiv hA).symm fun i ↦ (z i).1.2), hfree, ?_, fun C i w q hq ↦ ?_⟩
  · rw [hs', funext hi₀]
    exact (hcar _ _ z).mpr hz₀
  rw [hs'] at hq
  let z' : ∀ i, Unknowns R₀ R₁ β C i := fun i ↦
    ((G.coord (R := R₀ ⊗[k] C) q.1 i, G.coord (R := R₁ ⊗[k] C) q.2 i), fun x ↦ w (v₀ x))
  have hq₀ : ((G.pointsEquiv hA).symm fun i ↦ (z' i).1.1) = q.1 :=
    (G.pointsEquiv hA).symm_apply_apply _
  have hq₁ : ((G.pointsEquiv hA).symm fun i ↦ (z' i).1.2) = q.2 :=
    (G.pointsEquiv hA).symm_apply_apply _
  have hz' := (hcar C (pointsMap k H ((chartFunctor R).map i).hom g) z').mp (by
    rw [hq₀, hq₁]
    exact hq)
  have key (h : B ⟶ C) (hj : j ≫ h = i)
      (hx : ∀ i a, h (x (e ⟨i, a⟩)) = κ i C (z' i) a) : mapUnknowns h z = z' := by
    refine (hF C (pointsMap k H ((chartFunctor R).map i).hom g)).1 (funext fun l ↦ Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (hz' l).symm
      have eg : pointsMap k H ((chartFunctor R).map i).hom g = pointsMap k H
          ((chartFunctor R).map h).hom (pointsMap k H ((chartFunctor R).map j).hom g) := by
        rw [← hj]
        exact (map_map (chartFunctor R ⋙ pointsFunctor k H) j h g).symm
      dsimp only
      rw [eg, ← G.pointsMap_arrowError hA hs, G.coord_pointsMap]
      exact (congrArg _ (hz₀ l)).trans (map_zero _)
    · exact funext fun a ↦ (hκ l h (z l) a).symm.trans
        ((congrArg h (congrFun (hz₁ l) a)).trans (hx l a))
  have hp₀ (h : B ⟶ C) (l : I) : G.coord (R := R₀ ⊗[k] C) (pointsMap k H
      ((chartFunctor R₀).map h).hom ((G.pointsEquiv hA).symm fun i ↦ (z i).1.1)) l =
        (mapUnknowns h z l).1.1 :=
    congrArg ((chartFunctor R₀).map h) (congrFun (G.coord_pointsEquiv_symm hA _) l)
  have hp₁ (h : B ⟶ C) (l : I) : G.coord (R := R₁ ⊗[k] C) (pointsMap k H
      ((chartFunctor R₁).map h).hom ((G.pointsEquiv hA).symm fun i ↦ (z i).1.2)) l =
        (mapUnknowns h z l).1.2 :=
    congrArg ((chartFunctor R₁).map h) (congrFun (G.coord_pointsEquiv_symm hA _) l)
  obtain ⟨h, ⟨hj, hx⟩, huniq⟩ := hfree C i fun a ↦ κ _ C (z' (e.symm a).1) (e.symm a).2
  have hz'' := key h hj fun i a ↦ by rw [hx, Equiv.symm_apply_apply]
  refine ⟨h, ⟨hj, (hv₀ _).unique (fun x ↦ (congrArg h (hi₀ x)).trans
    (congrFun (congrArg Prod.snd (congrFun hz'' (β x))) ⟨x, rfl⟩)) fun x ↦ rfl, Prod.ext
    (G.ext_coord (R := R₀ ⊗[k] C) hA fun l ↦ (hp₀ h l).trans
      (congrArg (fun x ↦ x.1.1) (congrFun hz'' l)))
    (G.ext_coord (R := R₁ ⊗[k] C) hA fun l ↦ (hp₁ h l).trans
      (congrArg (fun x ↦ x.1.2) (congrFun hz'' l)))⟩, fun h' hh' ↦ huniq h' ⟨hh'.1, fun a ↦ ?_⟩⟩
  obtain ⟨⟨l, a⟩, rfl⟩ := e.surjective a
  have e' : mapUnknowns h' z l = z' l := Prod.ext (Prod.ext
    ((hp₀ h' l).symm.trans (congrArg (fun q ↦ G.coord (R := R₀ ⊗[k] C) q.1 l) hh'.2.2))
    ((hp₁ h' l).symm.trans (congrArg (fun q ↦ G.coord (R := R₁ ⊗[k] C) q.2 l) hh'.2.2)))
    (funext fun ⟨x, hx⟩ ↦ by
      subst hx
      exact (congrArg h' (hi₀ x)).symm.trans (congrArg (fun e : A₀ ⟶ C ↦ e (v₀ x)) hh'.2.1))
  rw [Equiv.symm_apply_apply, ← e']
  exact (congrArg h' (congrFun (hz₁ l) a)).symm.trans (hκ l h' (z l) a)

end PositiveGradedBialgebra.Generators
